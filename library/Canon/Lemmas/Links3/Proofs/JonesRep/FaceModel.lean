import Canon.Lemmas.JonesRep.Cable.FaceRep
import Canon.Published3.FaceModel.BraidRep

/-!
# Face models on the vertices `0, …, r - 1`

`JonesRep.Face` treats the face models on the graphs with the vertices `0, …, r - 1` and the walks
that start at the vertex `1`.  For `r > 1` their walks, generators, braid relations and braid group
representations are those of `Published3.FaceModel`; for `r ≤ 1` there are no such walks.
-/

open Matrix JonesRep

namespace Published3.Links.FaceModel

variable {r : ℕ} {adm : ℕ → ℕ → Prop} (B : ℕ → ℕ → ℕ → ℕ → ℂ) {n : ℕ} (h1 : 1 < r) {ℓ : Fin r}

/-- The neighbours of a vertex. -/
abbrev adj (r : ℕ) (adm : ℕ → ℕ → Prop) (v w : Fin r) : Prop :=
  adm v w

/-- The weight of the face with the corners `v`, `d`, `w`, `u` on the left, below, on the right and
above. -/
def weight (r : ℕ) (v d w u : Fin r) : ℂ :=
  B v w u d

/-- The walks from `1` to `ℓ`. -/
def walkEquiv : Face.Walk r adm n ℓ ≃ FaceModel.Walk (adj r adm) n ⟨1, h1⟩ ℓ :=
  Equiv.subtypeEquivRight fun _ => and_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩
    (and_congr Fin.ext_iff.symm Iff.rfl)

/-- The matrix of a generator on the walks from `1` to `ℓ`. -/
theorem reindex_gen (i : Fin (n - 1)) :
    reindex (walkEquiv h1) (walkEquiv h1) (Face.gen r adm B n ℓ i) =
      FaceModel.generator (adj r adm) (weight B r) n ⟨1, h1⟩ ℓ i := by
  ext p q
  simp only [reindex_apply, submatrix_apply, Face.gen_apply, FaceModel.generator, of_apply]
  rw [Face.Walk.vertex_of_lt _ (by omega), Face.Walk.vertex_of_lt _ (by omega),
    Face.Walk.vertex_of_lt _ (by omega), Face.Walk.vertex_of_lt _ (by omega)]
  rfl

/-- The generators of all sectors at once. -/
theorem reindex_braid (i : Fin (n - 1)) (ℓ : Fin r) :
    reindex (walkEquiv h1) (walkEquiv h1) (Face.braid r adm B n i ℓ) =
      FaceModel.generator (adj r adm) (weight B r) n ⟨1, h1⟩ ℓ i :=
  reindex_gen B h1 i

variable [DecidableRel adm]

/-- The matrices on the walks from `1` to `ℓ`. -/
def matrixEquiv : Matrix (Face.Walk r adm n ℓ) (Face.Walk r adm n ℓ) ℂ ≃ₐ[ℂ]
    Matrix (FaceModel.Walk (adj r adm) n ⟨1, h1⟩ ℓ) (FaceModel.Walk (adj r adm) n ⟨1, h1⟩ ℓ) ℂ :=
  reindexAlgEquiv ℂ ℂ (walkEquiv h1)

/-- Corresponding generators. -/
theorem matrixEquiv_gen (i : Fin (n - 1)) : matrixEquiv h1 (Face.gen r adm B n ℓ i) =
    FaceModel.generator (adj r adm) (weight B r) n ⟨1, h1⟩ ℓ i :=
  reindex_gen B h1 i

/-- Corresponding matrices are unitary at the same time. -/
theorem matrixEquiv_mem_unitaryGroup_iff
    (M : Matrix (Face.Walk r adm n ℓ) (Face.Walk r adm n ℓ) ℂ) :
    matrixEquiv h1 M ∈ unitaryGroup _ ℂ ↔ M ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, mem_unitaryGroup_iff, ← (matrixEquiv h1).injective.eq_iff, map_mul,
    map_one]
  rfl

variable {B} in
/-- A braided model of `Published3.FaceModel` is one of `JonesRep.Face`. -/
theorem isBraided_of (h : FaceModel.IsUnitaryBraided (adj r adm) (weight B r) n ⟨1, h1⟩ ℓ) :
    Face.IsBraided r adm B n ℓ := by
  have hk : ∀ k, k + 2 ≤ n → ∃ i : Fin (n - 1), (i : ℕ) = k := fun k hk => ⟨⟨k, by omega⟩, rfl⟩
  constructor
  · intro k hkn
    obtain ⟨i, rfl⟩ := hk k hkn
    rw [← matrixEquiv_mem_unitaryGroup_iff h1, matrixEquiv_gen]
    exact h.unitary i
  · intro k k' hkk hkn
    obtain ⟨i, rfl⟩ := hk k (by omega)
    obtain ⟨j, rfl⟩ := hk k' hkn
    apply (matrixEquiv h1).injective
    rw [map_mul, map_mul, matrixEquiv_gen, matrixEquiv_gen]
    exact FaceModel.generator_comm (adj := adj r adm) (weight B r) (Or.inl hkk)
  · intro k hkn
    obtain ⟨i, rfl⟩ := hk k (by omega)
    obtain ⟨j, hj⟩ := hk (i + 1) (by omega)
    rw [← hj]
    apply (matrixEquiv h1).injective
    rw [map_mul, map_mul, map_mul, map_mul, matrixEquiv_gen, matrixEquiv_gen]
    exact h.braid i j hj.symm

/-- **The braid relations.**  The two notions of a face model with a unitary braid group
representation agree. -/
theorem isBraided_iff : Face.IsBraided r adm B n ℓ ↔
    FaceModel.IsUnitaryBraided (adj r adm) (weight B r) n ⟨1, h1⟩ ℓ := by
  refine ⟨fun h => ⟨fun i => ?_, fun i j hij => ?_⟩, isBraided_of h1⟩
  · rw [← matrixEquiv_gen, matrixEquiv_mem_unitaryGroup_iff]
    exact h.mem_unitaryGroup i (by omega)
  · have := h.braid i (by omega)
    rw [hij] at this
    simp only [← matrixEquiv_gen, ← map_mul, this]

variable {B}

/-- **The representation by unitary matrices.** -/
theorem matrixEquiv_hom (h : Face.IsBraided r adm B n ℓ) (b : Braid.BraidGroup n) :
    matrixEquiv h1 (h.hom b).1 = (FaceModel.braidRep ((isBraided_iff B h1).1 h) b).1 := by
  let f : unitaryGroup (Face.Walk r adm n ℓ) ℂ →*
      unitaryGroup (FaceModel.Walk (adj r adm) n ⟨1, h1⟩ ℓ) ℂ :=
    { toFun u := ⟨matrixEquiv h1 u.1, (matrixEquiv_mem_unitaryGroup_iff h1 _).2 u.2⟩
      map_one' := Subtype.ext (map_one (matrixEquiv h1))
      map_mul' u v := Subtype.ext (map_mul (matrixEquiv h1) u.1 v.1) }
  have e : f.comp h.hom = FaceModel.braidRep ((isBraided_iff B h1).1 h) := by
    refine Braid.BraidGroup.hom_ext fun i => Subtype.ext ?_
    rw [FaceModel.braidRep, Braid.BraidGroup.lift_σ]
    exact (congrArg (matrixEquiv h1) (h.hom_σ i)).trans (matrixEquiv_gen B h1 i)
  exact congrArg Subtype.val (DFunLike.congr_fun e b)

/-- **The representation on the functions on the walks.** -/
theorem rep_apply (h : Face.IsBraided r adm B n ℓ) (b : Braid.BraidGroup n)
    (f : FaceModel.Walk (adj r adm) n ⟨1, h1⟩ ℓ → ℂ) :
    h.rep b (f ∘ walkEquiv h1) =
      ((FaceModel.braidRep ((isBraided_iff B h1).1 h) b).1 *ᵥ f) ∘ walkEquiv h1 := by
  rw [← matrixEquiv_hom h1 h, h.rep_apply, toLin'_apply]
  ext p
  exact Fintype.sum_equiv (walkEquiv h1) _ _ fun q => by simp [matrixEquiv]

end Published3.Links.FaceModel
