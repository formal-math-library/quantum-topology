/-
The p-DG algebra of endomorphisms of a vector space without differential, and its column module.
-/
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.Morita.K0

/-!
# Matrix algebras and their column modules

For use in tests: the endomorphisms of `kⁿ`, in degree zero and with the zero differential, are a
p-DG algebra, and `kⁿ` is a p-DG module over it.  If `n` is not zero in the field `k`, tensoring
with this module is an equivalence of derived categories.
-/

noncomputable section

namespace Published3.PDG.Column

universe u

open _root_.PDG

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (δ : ℤ) (n : ℕ)

/-- A module in degree zero is the direct sum of its pieces. -/
theorem isInternal_zero (M : Type*) [AddCommGroup M] [Module k M] :
    DirectSum.IsInternal fun i : ℤ => if i = 0 then (⊤ : Submodule k M) else ⊥ :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
      · simp [hi])
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp)))

/-- The endomorphisms of `kⁿ`, in degree zero and with the zero differential. -/
def endAlg : Alg k p δ where
  carrier := Module.End k (Fin n → k)
  grading i := if i = 0 then ⊤ else ⊥
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := by simp
          mul_mem := fun {i j} a b ha hb => by
            rcases eq_or_ne i 0 with rfl | hi
            · rcases eq_or_ne j 0 with rfl | hj
              · simp
              · simp_all
            · simp_all }
      isInternal := isInternal_zero k _
      leibniz := fun a b => by simp
      map_mem := fun i a _ => by simp
      pow_eq_zero := zero_pow (Fact.out : p.Prime).ne_zero }

/-- The column module `kⁿ`. -/
def column : Mod (endAlg k p δ n) :=
  letI : Module (endAlg k p δ n).carrier (Fin n → k) :=
    inferInstanceAs (Module (Module.End k (Fin n → k)) (Fin n → k))
  haveI : IsScalarTower k (endAlg k p δ n).carrier (Fin n → k) :=
    inferInstanceAs (IsScalarTower k (Module.End k (Fin n → k)) (Fin n → k))
  { carrier := Fin n → k
    grading := fun i => if i = 0 then ⊤ else ⊥
    d := 0
    isInternal := isInternal_zero k _
    smul_mem := fun i j a m ha hm => by
      change a ∈ (if i = 0 then (⊤ : Submodule k (Module.End k (Fin n → k))) else ⊥) at ha
      rcases eq_or_ne i 0 with rfl | hi
      · rcases eq_or_ne j 0 with rfl | hj
        · simp
        · rw [if_neg hj, Submodule.mem_bot] at hm
          rw [hm, smul_zero]
          exact zero_mem _
      · rw [if_neg hi] at ha
        obtain rfl : a = (0 : Module.End k (Fin n → k)) := (Submodule.mem_bot k).1 ha
        exact zero_mem _
    map_mem := fun i m _ => by simp
    leibniz := fun a m => by
      change (0 : Fin n → k) = (0 : Module.End k (Fin n → k)) m + a • 0
      rw [smul_zero, LinearMap.zero_apply, add_zero]
    pow_eq_zero := zero_pow (Fact.out : p.Prime).ne_zero }

variable [NeZero n]

/-- The standard basis of `kⁿ` as a matrix frame of the endomorphism algebra. -/
def frame : MatrixFrame (endAlg k p δ n) where
  U := Fin n → k
  ι := Fin n
  isNonempty := ⟨0⟩
  basis := Pi.basisFun k (Fin n)
  deg _ := 0
  dU := 0
  dU_mem l := zero_mem _
  dU_pow := zero_pow (Fact.out : p.Prime).ne_zero
  j := AlgHom.id k (Module.End k (Fin n → k))
  j_mem i l := by
    change _ ∈ (if (0 : ℤ) - 0 = 0 then (⊤ : Submodule k (Module.End k (Fin n → k))) else ⊥)
    exact Submodule.mem_top
  j_d e := by
    change (0 : Module.End k (Fin n → k)) = 0 * e - e * 0
    simp

/-- The column module is the module of the matrix units. -/
def generator : MatrixFrame.Generator (frame k p δ n) where
  P := column k p δ n
  u := LinearMap.id
  u_mem l := by
    change _ ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k (Fin n → k)) else ⊥)
    exact Submodule.mem_top
  u_d w := rfl
  i₀ := (0 : Fin n)
  C := LinearMap.range (Algebra.linearMap k (Module.End k (Fin n → k)))
  units :=
    { equivariant := fun e w => rfl
      generated := fun x => ⟨(LinearMap.proj (0 : Fin n)).smulRight x, by
        change (Pi.basisFun k (Fin n)) 0 0 • x = x
        simp⟩
      faithful := fun a b h => LinearMap.ext fun x => LinearMap.congr_fun h x
      central := by
        rintro _ ⟨r, rfl⟩ a
        exact Algebra.commutes r a
      rankOne := fun x => ⟨_, ⟨(x : Fin n → k) 0, rfl⟩, rfl⟩ }

/-- The first coefficient of an equivariant map from the frame to the column module. -/
def coeff : (frame k p δ n).maps (generator k p δ n).P →ₗ[k] k where
  toFun f := (f.1 (Pi.single (0 : Fin n) (1 : k)) : Fin n → k) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every equivariant map from the frame to the column module is a scalar. -/
theorem coeff_smul (f : (frame k p δ n).maps (generator k p δ n).P) :
    coeff k p δ n f • (generator k p δ n).uMap = f := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : ∀ v : Fin n → k,
      ((LinearMap.proj (0 : Fin n)).smulRight v : Module.End k (Fin n → k)) (Pi.single 0 1) = v :=
    fun v => by simp
  exact (f.2 ((LinearMap.proj (0 : Fin n)).smulRight (w : Fin n → k))
    (Pi.single (0 : Fin n) (1 : k))).symm.trans (congrArg f.1 (h1 w))

/-- The scalars are the equivariant maps from the frame to the column module. -/
theorem isUnital_generator : (generator k p δ n).IsUnital := by
  have h0 : (frame k p δ n).mapsD (generator k p δ n).P = 0 :=
    LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun w => sub_eq_zero.2 (map_zero f.1).symm
  refine ⟨coeff k p δ n, fun i hi f hf => ?_, fun f => ?_, ?_, 0, fun i f hf => zero_mem _,
    fun f => ?_⟩
  · have h : f.1 (Pi.single (0 : Fin n) (1 : k)) ∈
        (if 0 + i = 0 then (⊤ : Submodule k (Fin n → k)) else ⊥) := by
      have := (MatrixFrame.mem_mapsGrading _ _).1 hf (0 : Fin n)
      rwa [show (frame k p δ n).basis (0 : Fin n) = (Pi.single (0 : Fin n) (1 : k) : Fin n → k) from
        Pi.basisFun_apply k (Fin n) 0] at this
    rw [zero_add, if_neg hi] at h
    exact congrFun ((Submodule.mem_bot k).1 h) 0
  · rw [h0, LinearMap.zero_apply, map_zero]
  · exact Pi.single_eq_same (M := fun _ => k) (0 : Fin n) 1
  · rw [coeff_smul, sub_self]
    simp

/-- If `n` is not zero in `k`, tensoring with the column module is a Morita equivalence. -/
theorem isMorita_column [CharP k p] (hn : (n : k) ≠ 0) :
    (column k p δ n).IsMorita (Ground.alg k p δ) :=
  (generator k p δ n).isMorita (Ground.bijective_algebraMap k p δ) (isUnital_generator k p δ n)
    (by rwa [show Fintype.card (frame k p δ n).ι = n from Fintype.card_fin n])

end Published3.PDG.Column
