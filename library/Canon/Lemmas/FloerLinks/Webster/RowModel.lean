/-
Lemmas only: the module of a row models the integral form of the tensor product of its labels.
-/
import Canon.Lemmas.FloerLinks.Webster.EndLattice
import Canon.Lemmas.FloerLinks.Webster.LatticeModel

/-!
# The module of a row as a specialised lattice

The module of a row of ends, with the vectors of the words between the ends, is a model of the
integral form of the tensor product of the modules of the labels, by induction on the ends from
the left.

## Main results

* `FloerLinks.Webster.isLatticeModel_row`.
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup CategoryTheory
open RibbonDiagramB (listRow)

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {q : ℤ[T;T⁻¹]ˣ} (col : Colouring C hC hN q w)

omit [DecidableEq I] in
/-- The ends of a row with words have the objects of the ends of the row. -/
theorem map_ofFn_rev {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (b : Fin n → List I) :
    (List.ofFn fun a : Fin n => (r a.rev, b a.rev)).map
        (fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1) = rowList col.obj r := by
  rw [List.map_ofFn]
  rfl

/-- The vector of words in the module of a row. -/
def rowWordVec {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (b : Fin n → List I) :
    (RibbonDiagramB.obj (rowObj col.obj r)).obj.V :=
  (eqToHom (congrArg (fun L => RibbonDiagramB.obj (listRow L)) (map_ofFn_rev col r b))).hom.1
    (listVec col (List.ofFn fun a : Fin n => (r a.rev, b a.rev)))

omit [DecidableEq I] in
/-- Transports of the vector of equal lists agree. -/
theorem listVec_congr {L L' : List (((I → ℕ) × Bool) × List I)} (h : L = L')
    {Z : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (hZ : RibbonDiagramB.obj (listRow (L.map fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1)) = Z)
    (hZ' : RibbonDiagramB.obj (listRow (L'.map fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1)) = Z) :
    (eqToHom hZ).hom.1 (listVec col L) = (eqToHom hZ').hom.1 (listVec col L') := by
  subst h
  rfl

omit [DecidableEq I] in
/-- The product of an end with a row is the row with the end added, compatibly with the
vectors. -/
theorem exists_consEquiv (ε : (I → ℕ) × Bool)
    (Ls : List (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q × Bool)) :
    ∃ f : (LusztigRep.tensorObj (RibbonDiagramB.signedObj (signed col.obj ε)).obj
        (RibbonDiagramB.obj (listRow Ls)).obj).V ≃ₗ[ℤ[T;T⁻¹]]
        (RibbonDiagramB.obj (listRow (signed col.obj ε :: Ls))).obj.V,
      (∀ a z, f ((LusztigRep.tensorObj (RibbonDiagramB.signedObj (signed col.obj ε)).obj
          (RibbonDiagramB.obj (listRow Ls)).obj).ρ a z) =
        (RibbonDiagramB.obj (listRow (signed col.obj ε :: Ls))).obj.ρ a (f z)) ∧
      ∀ (L : List (((I → ℕ) × Bool) × List I))
        (hL : L.map (fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1) = Ls) (b : List I)
        (hL' : ((ε, b) :: L).map (fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1) = signed col.obj ε :: Ls),
        f (b.foldl (fun z i => (LusztigRep.tensorObj (RibbonDiagramB.signedObj (signed col.obj ε)).obj
            (RibbonDiagramB.obj (listRow Ls)).obj).ρ
              (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1) z)
            (col.signedVec ε ⊗ₜ[ℤ[T;T⁻¹]]
              ((eqToHom (congrArg (fun L => RibbonDiagramB.obj (listRow L)) hL)).hom.1
                (listVec col L) : (RibbonDiagramB.obj (listRow Ls)).obj.V))) =
          (eqToHom (congrArg (fun L => RibbonDiagramB.obj (listRow L)) hL')).hom.1
            (listVec col ((ε, b) :: L)) := by
  let Y := (RibbonDiagramB.signedObj (signed col.obj ε)).obj
  cases Ls with
  | nil =>
    have hf := LusztigRep.isRepHom_rid_tensorObj Y
    refine ⟨TensorProduct.rid ℤ[T;T⁻¹] Y.V, fun a z => LinearMap.congr_fun (hf a) z,
      fun L hL b hL' => ?_⟩
    obtain rfl := List.map_eq_nil_iff.1 hL
    show TensorProduct.rid ℤ[T;T⁻¹] Y.V (b.foldl _ (col.signedVec ε ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) =
      applyF Y b (col.signedVec ε)
    refine (List.foldl_hom (l := b)
      (g₂ := fun z i => Y.ρ (RestrictedUq.F
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1) z)
      (TensorProduct.rid ℤ[T;T⁻¹] Y.V) fun z i =>
      (LinearMap.congr_fun (hf _) z).symm).symm.trans ?_
    exact congrArg (List.foldl _ · b) (one_smul _ _)
  | cons a Ls =>
    refine ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun L hL b hL' => ?_⟩
    obtain ⟨a', L', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hL
    rfl

omit [DecidableEq I] in
/-- Equal objects are isomorphic by the transport. -/
theorem exists_linearEquiv_of_eq
    {Z Z' : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q} (h : Z = Z') :
    ∃ f : Z.obj.V ≃ₗ[ℤ[T;T⁻¹]] Z'.obj.V, (∀ a z, f (Z.obj.ρ a z) = Z'.obj.ρ a (f z)) ∧
      ∀ {Z₀ : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q} (h₀ : Z₀ = Z) z,
        f ((eqToHom h₀).hom.1 z) = (eqToHom (h₀.trans h)).hom.1 z := by
  subst h
  exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩

omit [DecidableEq I] in
/-- **A row is the product of its last end with the row of the others**, compatibly with the
vectors of words. -/
theorem exists_rowEquiv {n : ℕ} (r : Fin (n + 1) → (I → ℕ) × Bool) :
    ∃ f : (LusztigRep.tensorObj (RibbonDiagramB.signedObj (signed col.obj (r (Fin.last n)))).obj
        (RibbonDiagramB.obj (rowObj col.obj fun m : Fin n => r m.castSucc)).obj).V ≃ₗ[ℤ[T;T⁻¹]]
        (RibbonDiagramB.obj (rowObj col.obj r)).obj.V,
      (∀ a z, f ((LusztigRep.tensorObj (RibbonDiagramB.signedObj (signed col.obj (r (Fin.last n)))).obj
          (RibbonDiagramB.obj (rowObj col.obj fun m : Fin n => r m.castSucc)).obj).ρ a z) =
        (RibbonDiagramB.obj (rowObj col.obj r)).obj.ρ a (f z)) ∧
      ∀ b : Fin (n + 1) → List I, f ((b (Fin.last n)).foldl (fun z i => (LusztigRep.tensorObj
          (RibbonDiagramB.signedObj (signed col.obj (r (Fin.last n)))).obj
          (RibbonDiagramB.obj (rowObj col.obj fun m : Fin n => r m.castSucc)).obj).ρ (RestrictedUq.F
            (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1) z)
          (col.signedVec (r (Fin.last n)) ⊗ₜ[ℤ[T;T⁻¹]]
            rowWordVec col (fun m : Fin n => r m.castSucc) fun m => b m.castSucc)) =
        rowWordVec col r b := by
  let r' : Fin n → (I → ℕ) × Bool := fun m => r m.castSucc
  have hcons : ∀ b : Fin (n + 1) → List I,
      (List.ofFn fun a : Fin (n + 1) => (r a.rev, b a.rev)) =
        (r (Fin.last n), b (Fin.last n)) ::
          List.ofFn fun a : Fin n => (r' a.rev, b a.rev.castSucc) := fun b => by
    rw [List.ofFn_succ, Fin.rev_zero]
    simp only [Fin.rev_succ, r']
  have hrow : signed col.obj (r (Fin.last n)) :: rowList col.obj r' = rowList col.obj r := by
    rw [rowList, rowList, List.ofFn_succ, Fin.rev_zero]
    simp only [Fin.rev_succ, r']
  obtain ⟨f, hf, hfvec⟩ := exists_consEquiv col (r (Fin.last n)) (rowList col.obj r')
  obtain ⟨f', hf', hfeq⟩ := exists_linearEquiv_of_eq
    (congrArg (fun L => RibbonDiagramB.obj (listRow L)) hrow)
  refine ⟨f.trans f', fun a z => (congrArg f' (hf a z)).trans (hf' a _), fun b => ?_⟩
  have hL := map_ofFn_rev col r' fun m => b m.castSucc
  have hL' : (((r (Fin.last n), b (Fin.last n)) ::
      List.ofFn fun a : Fin n => (r' a.rev, b a.rev.castSucc)).map fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1) =
        signed col.obj (r (Fin.last n)) :: rowList col.obj r' :=
    congrArg (signed col.obj (r (Fin.last n)) :: ·) hL
  refine Eq.trans (congrArg f' (hfvec _ hL (b (Fin.last n)) hL')) ?_
  rw [hfeq, rowWordVec]
  exact (listVec_congr col (hcons b) _ _).symm

section Spanning

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

omit [DecidableEq I] in
/-- Products with an end are spanned by the vectors of words of the factors. -/
theorem span_tensor_lowered_eq_top
    {Y X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q} {x : I → ℤ} {v : Y.V}
    (hv : v ∈ Y.weight x) (hY : lowerSpan R Y v = ⊤) {ι : Type*} {vec : ι → X.V}
    (hX : Submodule.span R (Set.range fun b => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] vec b) = ⊤) :
    Submodule.span R (Set.range fun p : ι × List I => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      p.2.foldl (fun z i => RestrictedUq.tensorRep
        (ReductiveDatum.simplyConnected C hC hN).isFiniteType Y.ρ X.ρ (RestrictedUq.F
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1) z)
        (v ⊗ₜ[ℤ[T;T⁻¹]] vec p.1)) = ⊤ := by
  let G := ReductiveDatum.simplyConnected C hC hN
  let ρ' := RestrictedUq.tensorRep G.isFiniteType Y.ρ X.ρ
  let S : Submodule R (R ⊗[ℤ[T;T⁻¹]] (Y.V ⊗[ℤ[T;T⁻¹]] X.V)) :=
    Submodule.span R (Set.range fun p : ι × List I => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      p.2.foldl (fun z i => ρ' (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i 1) z)
        (v ⊗ₜ[ℤ[T;T⁻¹]] vec p.1))
  have hF : ∀ i, ∀ z ∈ S,
      (ρ' (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i 1)).baseChange R z ∈ S := by
    intro i z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨b, L⟩, rfl⟩ := hz
      refine Submodule.subset_span ⟨(b, L ++ [i]), ?_⟩
      simp only [LinearMap.baseChange_tmul, List.foldl_append]
      rfl
    | zero => simp
    | add a a' _ _ ha ha' => rw [map_add]; exact add_mem ha ha'
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hFF : ∀ i (y : Y.V) (z : X.V), (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (y ⊗ₜ[ℤ[T;T⁻¹]] z) ∈ S →
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (Y.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i 1) y ⊗ₜ[ℤ[T;T⁻¹]] z) +
        (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (Y.ρ (RestrictedUq.K G.latticeDatum ℤ[T;T⁻¹] q
          (-G.latticeDatum.root i)) y ⊗ₜ[ℤ[T;T⁻¹]]
            X.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i 1) z) ∈ S := by
    intro i y z h
    have h' := hF i _ h
    rw [LinearMap.baseChange_tmul] at h'
    simp only [ρ'] at h'
    rwa [RestrictedUq.tensorRep_F_one, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.tmul_add] at h'
  let e' := TensorProduct.AlgebraTensorModule.distribBaseChange ℤ[T;T⁻¹] R Y.V X.V
  have hword : ∀ (L : List I) (u : R ⊗[ℤ[T;T⁻¹]] X.V),
      e'.symm (((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] lowerWord Y L v) ⊗ₜ[R] u) ∈ S := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro u
      have hu : u ∈ Submodule.span R (Set.range fun b => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] vec b) :=
        hX ▸ Submodule.mem_top
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨b, rfl⟩ := hu
        exact Submodule.subset_span ⟨(b, []), by
          simp [e', lowerWord]⟩
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem S
      | add a a' _ _ ha ha' => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha ha'
      | smul c a _ ha =>
        rw [TensorProduct.tmul_smul, map_smul]
        exact Submodule.smul_mem _ c ha
    | append_singleton L i ih =>
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem S
      | add a a' ha ha' => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha ha'
      | tmul c z =>
        have hlift : ∀ (y : Y.V) (z : X.V), e'.symm (((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] y) ⊗ₜ[R]
            ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] z)) = (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (y ⊗ₜ[ℤ[T;T⁻¹]] z) := fun y z => by
          rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul]
        have h1 := hFF i _ z (hlift _ _ ▸ ih ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] z))
        have h2 := ih ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
          X.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i 1) z)
        rw [hlift] at h2
        rw [← lowerWord_concat, Y.K_apply _ _ _ (lowerWord_mem_weight Y hv L)] at h1
        obtain ⟨γ, hγ⟩ : ∃ γ : ℤ[T;T⁻¹], ∀ z' : X.V, (1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
            (((((q ^ (-G.latticeDatum.root i) (x - (L.map G.root).sum) : ℤ[T;T⁻¹]ˣ)) :
              ℤ[T;T⁻¹]) • lowerWord Y L v) ⊗ₜ[ℤ[T;T⁻¹]] z') =
            algebraMap ℤ[T;T⁻¹] R γ • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (lowerWord Y L v ⊗ₜ[ℤ[T;T⁻¹]] z')) :=
          ⟨_, fun z' => by
            rw [algebraMap_smul, ← TensorProduct.tmul_smul]
            exact congrArg _ (TensorProduct.smul_tmul' _ _ _).symm⟩
        have h4 : (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (lowerWord Y (L ++ [i]) v ⊗ₜ[ℤ[T;T⁻¹]] z) ∈ S := by
          refine (Submodule.add_mem_iff_left S ?_).1 h1
          rw [hγ]
          exact Submodule.smul_mem S _ h2
        have h5 := Submodule.smul_mem S c h4
        rw [← hlift, ← map_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one] at h5
        exact h5
  refine eq_top_iff.2 fun z _ => ?_
  rw [← e'.symm_apply_apply z]
  generalize e' z = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [map_add]; exact add_mem ha ha'
  | tmul a u =>
    have ha : a ∈ lowerSpan R Y v := hY ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨L, rfl⟩ := ha
      exact hword L u
    | zero => simp
    | add a a' _ _ ha ha' => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha ha'
    | smul c a _ ha =>
      rw [← TensorProduct.smul_tmul', map_smul]
      exact Submodule.smul_mem _ c ha

end Spanning

section Model

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w) (R : Type*) [CommRing R]
  [Nontrivial R] [Algebra ℤ[T;T⁻¹] R]
  (hR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap ℤ[T;T⁻¹] R (((S.q ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - 1)))

include hR

/-- **The module of a row models the lattice of its labels.** -/
theorem isLatticeModel_row : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
    IsLatticeModel R (labels C w r) (RibbonDiagramB.obj (rowObj col.obj r)).obj (rowWordVec col r)
  | 0, r => isLatticeModel_trivial (G := ReductiveDatum.simplyConnected C hC hN) (labels C w r)
      (rowWordVec col r) fun _ => rfl
  | n + 1, r => by
    obtain ⟨f, hf, hfvec⟩ := exists_rowEquiv col r
    exact (isLatticeModel_tensorObj (lam := labels C w r)
      (Y := (RibbonDiagramB.signedObj (signed col.obj (r (Fin.last n)))).obj)
      (v := col.signedVec (r (Fin.last n))) (μ := fun i => (labels C w r (Fin.last n) i : ℤ))
      (isLatticeModel_row fun m : Fin n => r m.castSucc) (fun _ => rfl)
      (fun N e deg he hspan =>
        exists_endLattice col R hR (r (Fin.last n)) rfl e deg he hspan)
      (vec' := fun b => (b (Fin.last n)).foldl (fun z i => (LusztigRep.tensorObj
        (RibbonDiagramB.signedObj (signed col.obj (r (Fin.last n)))).obj
        (RibbonDiagramB.obj (rowObj col.obj fun m : Fin n => r m.castSucc)).obj).ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i 1) z)
        (col.signedVec (r (Fin.last n)) ⊗ₜ[ℤ[T;T⁻¹]]
          rowWordVec col (fun m : Fin n => r m.castSucc) fun m => b m.castSucc))
      fun _ => rfl).congr f hf fun b => (hfvec b).symm

omit [Nontrivial R] in
/-- **The vectors of words span the module of a row** after extension of scalars. -/
theorem span_rowWordVec_eq_top : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
    Submodule.span R (Set.range fun b => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] rowWordVec col r b) = ⊤
  | 0, r => eq_top_iff.2 fun z _ => by
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | tmul c u =>
      have h : ∀ u : ℤ[T;T⁻¹], (c * algebraMap ℤ[T;T⁻¹] R u) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])) =
          c ⊗ₜ[ℤ[T;T⁻¹]] u := fun u => by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm, ← Algebra.smul_def,
          TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      exact h u ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun m => m.elim0, rfl⟩)
  | n + 1, r => by
    obtain ⟨f, hf, hfvec⟩ := exists_rowEquiv col r
    have h := span_tensor_lowered_eq_top R (signedVec_mem col (r (Fin.last n)))
      (lowerSpan_signedVec_eq_top col R hR (r (Fin.last n)))
      (span_rowWordVec_eq_top fun m : Fin n => r m.castSucc)
    refine Submodule.eq_top_iff'.2 fun z => ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective R (g := f.toLinearMap) f.surjective z
    have hy := h.ge (Submodule.mem_top (x := y))
    rw [← LinearMap.baseChange_eq_ltensor]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b, L⟩, rfl⟩ := hy
      refine Submodule.subset_span ⟨Fin.snoc (α := fun _ => List I) b L, ?_⟩
      refine Eq.trans ?_ (LinearMap.baseChange_tmul (f := f.toLinearMap) (A := R) 1 _).symm
      refine congrArg ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] ·) ((hfvec _).symm.trans (congrArg f ?_))
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    | zero => exact (map_zero (f.toLinearMap.baseChange R)).symm ▸ zero_mem _
    | add a a' _ _ ha ha' => exact (map_add (f.toLinearMap.baseChange R) a a').symm ▸ add_mem ha ha'
    | smul c a _ ha =>
      exact (map_smul (f.toLinearMap.baseChange R) c a).symm ▸ Submodule.smul_mem _ c ha

end Model

end FloerLinks.Webster
