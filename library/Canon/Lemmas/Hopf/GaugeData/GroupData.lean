/-
Local data of the lattice gauge theory of a group with a matrix representation.
-/
import Canon.Lemmas.Hopf.GaugeData.Basic
import Canon.Lemmas.Hopf.LatticeAlgebra.Characters
import Canon.Lemmas.Hopf.RMatrix
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# A group as local data

Let `K` be a group with a representation `ρ` of dimension `d`. The group algebra of `K` at every
vertex, with the R-matrix `1`, the tensor powers `ρ^{⊗I}` as labels and the identifications
`V^{⊗I} ⊗ V^{⊗J} = V^{⊗(I+J)}` as Clebsch–Gordan maps are local data
`Hopf.LatticeAlgebra.groupData`. The file also gives the graph with one edge.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

variable {d : ℕ} {K : Type*} [Group K]

/-- The tensor power of a matrix: its entry at `(γ, δ)` is `∏ M (γ m) (δ m)`. -/
def tensorPower (I : ℕ) : Matrix (Fin d) (Fin d) ℂ →* Matrix (Fin I → Fin d) (Fin I → Fin d) ℂ where
  toFun M := Matrix.of fun γ δ => ∏ m, M (γ m) (δ m)
  map_one' := by
    ext γ δ
    by_cases h : γ = δ
    · subst h
      simp [Matrix.one_apply_eq]
    · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
      simp only [Matrix.of_apply, Matrix.one_apply_ne h]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (Matrix.one_apply_ne hm)
  map_mul' M N := by
    ext γ δ
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The entries of a tensor power. -/
@[simp]
theorem tensorPower_apply (I : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (γ δ : Fin I → Fin d) :
    tensorPower I M γ δ = ∏ m, M (γ m) (δ m) :=
  rfl

/-- The entries of a tensor power at concatenated indices. -/
theorem tensorPower_append (I J : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (α α' : Fin I → Fin d)
    (β β' : Fin J → Fin d) :
    tensorPower (I + J) M (Fin.append α β) (Fin.append α' β') =
      tensorPower I M α α' * tensorPower J M β β' := by
  simp [Fin.prod_univ_add]

variable (ρ : K →* Matrix (Fin d) (Fin d) ℂ)

/-- The tensor power of a representation as a representation of the group algebra. -/
def powerRep (I : ℕ) : MonoidAlgebra ℂ K →ₐ[ℂ] Matrix (Fin I → Fin d) (Fin I → Fin d) ℂ :=
  MonoidAlgebra.lift ℂ _ K ((tensorPower I).comp ρ)

/-- The value of a tensor power on a group element. -/
@[simp]
theorem powerRep_single (I : ℕ) (g : K) (c : ℂ) :
    powerRep ρ I (MonoidAlgebra.single g c) = c • tensorPower I (ρ g) := by
  simp [powerRep]

/-- A term of the group algebra is a multiple of a group element. -/
theorem single_eq_smul (g : K) (c : ℂ) :
    MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
  simp

omit [Group K] in
/-- The coproduct of a group element. -/
theorem comul_single_one (g : K) :
    comul (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g 1 := by
  simp

/-- The Clebsch–Gordan map that identifies `V^{⊗I} ⊗ V^{⊗J}` with `V^{⊗(I+J)}`. -/
def appendCg (d I J L : ℕ) : Matrix (Fin L → Fin d) ((Fin I → Fin d) × (Fin J → Fin d)) ℂ :=
  Matrix.of fun γ x =>
    if h : L = I + J then (if γ = Fin.append x.1 x.2 ∘ Fin.cast h then 1 else 0) else 0

/-- The identification as a matrix. -/
theorem appendCg_apply (I J : ℕ) (γ : Fin (I + J) → Fin d)
    (x : (Fin I → Fin d) × (Fin J → Fin d)) :
    appendCg d I J (I + J) γ x = if γ = Fin.append x.1 x.2 then 1 else 0 := by
  simp [appendCg]

/-- A row of the identification has one entry `1`. -/
theorem sum_appendCg_mul (I J : ℕ) (α : Fin I → Fin d) (β : Fin J → Fin d)
    (f : (Fin I → Fin d) × (Fin J → Fin d) → ℂ) :
    ∑ x, appendCg d I J (I + J) (Fin.append α β) x * f x = f (α, β) := by
  rw [Finset.sum_eq_single (α, β)]
  · simp [appendCg_apply]
  · intro x _ hx
    have : Fin.append α β ≠ Fin.append x.1 x.2 := fun h => hx (Prod.ext
      (funext fun m => by simpa using (congrFun h (Fin.castAdd J m)).symm)
      (funext fun m => by simpa using (congrFun h (Fin.natAdd I m)).symm))
    simp [appendCg_apply, this]
  · simp

/-- The entries of the identification are real. -/
theorem star_appendCg (I J L : ℕ) (γ : Fin L → Fin d) (x : (Fin I → Fin d) × (Fin J → Fin d)) :
    star (appendCg d I J L γ x) = appendCg d I J L γ x := by
  simp only [appendCg, Matrix.of_apply]
  split_ifs <;> simp


/-- The local data of the gauge theory of a group with a matrix representation. -/
def groupData (S : Type*) : GaugeData (fun _ : S => MonoidAlgebra ℂ K) (fun I => Fin I → Fin d) where
  rMatrix _ := 1
  isUniversal _ := isUniversalRMatrix_one_iff.mpr fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g c =>
      rw [single_eq_smul g c, map_smul, map_smul]
      simp
  rep _ := powerRep ρ
  mult I J := Finsupp.single (I + J) 1
  cg _ I J L _ := appendCg d I J L
  cg_intertwine _ I J L a ξ := by
    obtain rfl := eq_add_of_fin_single a
    induction ξ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add ξ η hξ hη => simp [Matrix.add_mul, Matrix.mul_add, hξ, hη]
    | single g c =>
      rw [single_eq_smul g c]
      simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, comul_single_one, tensorMatrix_tmul]
      congr 1
      ext γ ⟨α, β⟩
      rw [← Fin.append_castAdd_natAdd (f := γ)]
      simp only [powerRep_single, one_smul, Matrix.mul_apply, sum_appendCg_mul]
      rw [Finset.sum_eq_single (Fin.append α β)]
      · simp [appendCg_apply, Fin.prod_univ_add]
      · intro δ _ hδ
        simp [appendCg_apply, hδ]
      · simp
  cg_adjoint _ I J L a ξ := by
    obtain rfl := eq_add_of_fin_single a
    induction ξ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add ξ η hξ hη => simp [Matrix.add_mul, Matrix.mul_add, hξ, hη]
    | single g c =>
      rw [single_eq_smul g c]
      simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, comul_single_one,
        TensorProduct.comm_tmul, tensorMatrix_tmul]
      congr 1
      ext ⟨α, β⟩ γ
      rw [← Fin.append_castAdd_natAdd (f := γ)]
      simp only [powerRep_single, one_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_appendCg]
      rw [Finset.sum_eq_single (Fin.append α β)]
      · simp only [mul_comm _ (appendCg d I J (I + J) (Fin.append _ _) _), sum_appendCg_mul]
        simp [appendCg_apply, Fin.prod_univ_add]
      · intro δ _ hδ
        simp [appendCg_apply, hδ]
      · simp
  cg_decompose _ I J := by
    refine ⟨fun v w h => funext fun x => ?_, fun w => ⟨fun x =>
      w ⟨I + J, ⟨0, by simp⟩, Fin.append x.1 x.2⟩, funext fun q => ?_⟩⟩
    · have h' := congrFun h ⟨I + J, ⟨0, by simp⟩, Fin.append x.1 x.2⟩
      simpa [Matrix.mulVec, dotProduct, sum_appendCg_mul] using h'
    · obtain ⟨L, a, γ⟩ := q
      obtain rfl := eq_add_of_fin_single a
      have ha : a = ⟨0, by simp⟩ := Fin.ext (by
        have h1 : (Finsupp.single (I + J) 1 : ℕ →₀ ℕ) (I + J) = 1 := Finsupp.single_eq_same
        have := a.isLt
        show a.val = 0
        omega)
      rw [← Fin.append_castAdd_natAdd (f := γ)]
      simp [Matrix.mulVec, dotProduct, sum_appendCg_mul, ha]
  phase _ _ _ := 1
  cg_normalised _ I J q r := by
    classical
    have hq : ∀ q : Σ L, Fin (Finsupp.single (I + J) 1 L) × (Fin L → Fin d),
        ∃ α β, q = ⟨I + J, ⟨0, by simp⟩, Fin.append α β⟩ := by
      rintro ⟨L, a, γ⟩
      obtain rfl := eq_add_of_fin_single a
      refine ⟨fun m => γ (Fin.castAdd J m), fun m => γ (Fin.natAdd I m), ?_⟩
      have ha : a = ⟨0, by simp⟩ := Fin.ext (by
        have h1 : (Finsupp.single (I + J) 1 : ℕ →₀ ℕ) (I + J) = 1 := Finsupp.single_eq_same
        have := a.isLt
        show a.val = 0
        omega)
      rw [ha, Fin.append_castAdd_natAdd]
    obtain ⟨α, β, rfl⟩ := hq q
    obtain ⟨α', β', rfl⟩ := hq r
    have h1 : TensorProduct.comm ℂ (MonoidAlgebra ℂ K) (MonoidAlgebra ℂ K) 1 = 1 := by
      rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]
    simp only [h1, map_one, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_appendCg, Circle.coe_one]
    rw [sum_appendCg_mul, appendCg_apply]
    refine ⟨fun h => ?_, fun h => if_neg fun h' => h (by rw [h'])⟩
    simp at h
    rw [if_pos h.symm]
  twist _ _ := ⟨AlgEquiv.refl, 1, isTwist_refl _, fun I => AlgHom.ext fun a => rfl,
    fun I J K a => by simp⟩

/-- The graph with two vertices and one edge; the link `true` points from `false` to `true`. -/
def segmentGraph : Combinatorics.CiliatedLinkGraph Bool Bool :=
  .ofRank (fun i => !i) id Bool.not_not (fun i => by cases i <;> decide)
    (fun i => if i then 1 else 0) (by decide)

/-- The ends of the links of the segment are different. -/
theorem segmentGraph_reverse_target (i : Bool) :
    segmentGraph.target (segmentGraph.reverse i) ≠ segmentGraph.target i := by
  cases i <;> decide

/-- The segment is a simple graph: its links have two different ends and are determined by
them. -/
theorem segmentGraph_simple :
    (∀ i, segmentGraph.target (segmentGraph.reverse i) ≠ segmentGraph.target i) ∧
      Function.Injective fun i =>
        (segmentGraph.target (segmentGraph.reverse i), segmentGraph.target i) :=
  ⟨segmentGraph_reverse_target, fun _ _ h => congrArg Prod.snd h⟩

end Hopf.LatticeAlgebra
