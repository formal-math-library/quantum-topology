/-
Decompositions of the velocities at a tuple in SU(n).
-/
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Index
import Canon.Lemmas.FurtherProofs.LaszloCone.Basic

/-!
# Decompositions of the velocities

The invariant form splits the velocities at a tuple in `SU(n)` into those of the conjugations and
the coclosed ones, and it projects them to the harmonic ones.  The differential of the relator is
onto the orthogonal complement of the infinitesimal stabiliser.

## Main definitions

* `LaszloCone.transverse`: the orthogonal complement of the infinitesimal stabiliser.
* `LaszloCone.coclosed`: the orthogonal complement of the velocities of the conjugations.

## Main results

* `LaszloCone.range_relatorMap`: the image of the differential of the relator.
* `LaszloCone.exists_harmonicProj`: the projection to the harmonic velocities.
* `LaszloCone.exists_orbitInverse`: the transverse part of a velocity.
-/

open Matrix FlatConnection FurtherTheory.Faithful
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

/-- A subspace and its orthogonal complement for a definite form are complementary. -/
theorem isCompl_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsRefl) (h : ∀ v, B v v = 0 → v = 0)
    (W : Submodule ℝ V) : IsCompl W (B.orthogonal W) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB).2
    (Submodule.disjoint_def.2 fun v hv hv' => h v (hv' v hv))

variable {g n : ℕ} {a : Tuple g n}

variable (g n) in
/-- The invariant form on the velocities at a tuple. -/
def velocityForm : LinearMap.BilinForm ℝ (Fin g × Fin 2 → suAlgebra n) :=
  ∑ x, (suForm n).comp (LinearMap.proj x) (LinearMap.proj x)

/-- The invariant form on the velocities as a sum. -/
theorem velocityForm_apply (u v : Fin g × Fin 2 → suAlgebra n) :
    velocityForm g n u v = ∑ x, suForm n (u x) (v x) := by
  simp [velocityForm, LinearMap.sum_apply]

/-- The form on the velocities is invariant. -/
theorem velocityForm_suAd (k : specialUnitaryGroup (Fin n) ℂ) (u v : Fin g × Fin 2 → suAlgebra n) :
    velocityForm g n u (fun x => suAd n k (v x)) =
      velocityForm g n (fun x => suAd n k⁻¹ (u x)) v := by
  simp only [velocityForm_apply, suForm_suAd_right]

/-- A subspace of velocities and its orthogonal complement are complementary. -/
theorem isCompl_velocityForm (W : Submodule ℝ (Fin g × Fin 2 → suAlgebra n)) :
    IsCompl W ((velocityForm g n).orthogonal W) := by
  refine isCompl_orthogonal (fun u v h => ?_) (fun u h => ?_) W
  · rw [velocityForm_apply] at h ⊢
    simpa only [suForm_comm] using h
  · rw [velocityForm_apply, Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Relator.suForm_self_nonneg (u x)] at h
    exact funext fun x => eq_zero_of_suForm_self (h x (Finset.mem_univ x))

variable (a) in
/-- The orthogonal complement of the infinitesimal stabiliser. -/
def transverse : Submodule ℝ (suAlgebra n) := (suForm n).orthogonal (LinearMap.ker (orbitMap a))

variable (a) in
/-- The orthogonal complement of the velocities of the conjugations. -/
def coclosed : Submodule ℝ (Fin g × Fin 2 → suAlgebra n) :=
  (velocityForm g n).orthogonal (LinearMap.range (orbitMap a))

variable (a) in
/-- The transverse space is a complement of the infinitesimal stabiliser. -/
theorem isCompl_transverse : IsCompl (LinearMap.ker (orbitMap a)) (transverse a) :=
  isCompl_orthogonal (fun X Y h => (suForm_comm Y X).trans h) (fun _ => eq_zero_of_suForm_self) _

variable (a) in
/-- **The image of the differential of the relator** is the transverse space. -/
theorem range_relatorMap : LinearMap.range (relatorMap a) = transverse a := by
  have h1 := Goldman.range_relatorDifferential
    (ρ := (suAd n).comp (FreeGroup.lift a))
    (a := fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2))
    (b := fun i => FreeGroup.of (i, 1)) (B := suForm n) (fun w X Y => suForm_suAd _ X Y)
    suForm_nondegenerate
    fun X Y h => (suForm_comm Y X).trans h
  have h2 : Goldman.fixedSpace ((suAd n).comp (FreeGroup.lift a))
      (fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2)) (fun i => FreeGroup.of (i, 1)) =
        LinearMap.ker (orbitMap a) := by
    ext X
    rw [Goldman.mem_fixedSpace, LinearMap.mem_ker, funext_iff]
    simp [orbitMap_apply, sub_eq_zero, Prod.forall, Fin.forall_fin_two, eq_comm (a := X)]
  rw [transverse, ← h2, ← h1]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun Z => ?_)
  exact ⟨fun x => ![Z.1 x.1, Z.2 x.1] x.2, rfl⟩

/-- The harmonic velocities are the coclosed ones that keep the relator to first order. -/
theorem mem_harmonic_iff {u : Fin g × Fin 2 → suAlgebra n} :
    u ∈ harmonic a ↔ relatorMap a u = 0 ∧ u ∈ coclosed a := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h X => ?_⟩
  · rintro _ ⟨X, rfl⟩
    exact (velocityForm_apply _ _).trans (h X)
  · exact (velocityForm_apply _ _).symm.trans (h _ ⟨X, rfl⟩)

/-- The orthogonal complement of an invariant subspace is invariant. -/
theorem suAd_mem_orthogonal {k : specialUnitaryGroup (Fin n) ℂ}
    {W : Submodule ℝ (Fin g × Fin 2 → suAlgebra n)}
    (hW : ∀ u ∈ W, (fun x => suAd n k⁻¹ (u x)) ∈ W) {v : Fin g × Fin 2 → suAlgebra n}
    (hv : v ∈ (velocityForm g n).orthogonal W) :
    (fun x => suAd n k (v x)) ∈ (velocityForm g n).orthogonal W := fun u hu =>
  (velocityForm_suAd k u v).trans (hv _ (hW u hu))

/-- The velocities of the conjugations commute with the stabiliser. -/
theorem orbitMap_suAd {k : specialUnitaryGroup (Fin n) ℂ} (hk : k ∈ stabiliser a)
    (X : suAlgebra n) : orbitMap a (suAd n k X) = fun x => suAd n k (orbitMap a X x) :=
  funext fun x => by
    rw [orbitMap_apply, orbitMap_apply, map_sub, suAd_comm_of_mem_stabiliser hk]

/-- The stabiliser preserves the coclosed velocities. -/
theorem suAd_mem_coclosed {k : specialUnitaryGroup (Fin n) ℂ} (hk : k ∈ stabiliser a)
    {u : Fin g × Fin 2 → suAlgebra n} (hu : u ∈ coclosed a) :
    (fun x => suAd n k (u x)) ∈ coclosed a := by
  refine suAd_mem_orthogonal ?_ hu
  rintro _ ⟨X, rfl⟩
  exact ⟨_, orbitMap_suAd (inv_mem hk) X⟩

variable (a) in
/-- **The projection to the harmonic velocities** commutes with the stabiliser. -/
theorem exists_harmonicProj : ∃ q : (Fin g × Fin 2 → suAlgebra n) →ₗ[ℝ] Harmonic a,
    (∀ w, q (Harmonic.incl a w) = w) ∧
      ∀ (k : stabiliser a) u, q (fun x => suAd n k.1 (u x)) = harmonicAd k (q u) := by
  let q := (harmonic a).projectionOnto _ (isCompl_velocityForm (harmonic a))
  have hq : ∀ (w : harmonic a) v, v ∈ (velocityForm g n).orthogonal (harmonic a) →
      q (w + v) = w := fun w v hv => by
    rw [map_add, Submodule.projectionOnto_apply_left,
      Submodule.projectionOnto_apply_of_mem_right _ hv, add_zero]
  refine ⟨q, fun w => Submodule.projectionOnto_apply_left _ _, fun k u => ?_⟩
  obtain ⟨w, v, hw, hv, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 (isCompl_velocityForm (harmonic a)).codisjoint u
  have h1 : (fun x => suAd n k.1 ((w + v) x)) =
      (harmonicAd k ⟨w, hw⟩).1 + fun x => suAd n k.1 (v x) := funext fun x => map_add _ _ _
  exact (congrArg q h1).trans ((hq _ _ (suAd_mem_orthogonal
    (fun u hu => (harmonicAd k⁻¹ ⟨u, hu⟩).2) hv)).trans
      (congrArg (harmonicAd k) (hq ⟨w, hw⟩ v hv)).symm)

variable (a) in
/-- **The transverse part of a velocity**: every velocity is the sum of that of the conjugation by
one transverse element and of a coclosed one. -/
theorem exists_orbitInverse : ∃ j : (Fin g × Fin 2 → suAlgebra n) →ₗ[ℝ] suAlgebra n,
    (∀ u, u - orbitMap a (j u) ∈ coclosed a) ∧
      ∀ X ∈ transverse a, ∀ u ∈ coclosed a, j (orbitMap a X + u) = X := by
  let A := (orbitMap a ∘ₗ (transverse a).subtype).coprod (coclosed a).subtype
  have hA : Function.Bijective A := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨X, u⟩ h => ?_, fun v => ?_⟩
    · have h1 : orbitMap a X + u.1 = 0 := h
      have hu : u = 0 := Subtype.ext (Submodule.disjoint_def.1
        (isCompl_velocityForm (LinearMap.range (orbitMap a))).disjoint u
          ⟨-X.1, by rw [map_neg, eq_neg_of_add_eq_zero_right h1]⟩ u.2)
      have hX : X = 0 := Subtype.ext (Submodule.disjoint_def.1 (isCompl_transverse a).disjoint X
        (by simpa [hu] using h1) X.2)
      rw [hX, hu]
      rfl
    · obtain ⟨_, u, ⟨X, rfl⟩, hu, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1
        (isCompl_velocityForm (LinearMap.range (orbitMap a))).codisjoint v
      obtain ⟨Y, Z, hY, hZ, rfl⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.1 (isCompl_transverse a).codisjoint X
      exact ⟨(⟨Z, hZ⟩, ⟨u, hu⟩), by simp [A, LinearMap.mem_ker.1 hY]⟩
  let e := LinearEquiv.ofBijective A hA
  refine ⟨(transverse a).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ e.symm.toLinearMap, fun u => ?_,
    fun X hX u hu => ?_⟩
  · have h : orbitMap a (e.symm u).1 + (e.symm u).2.1 = u := e.apply_symm_apply u
    show u - orbitMap a (e.symm u).1 ∈ _
    rw [sub_eq_of_eq_add' h.symm]
    exact (e.symm u).2.2
  · exact congrArg (fun p => (p.1 : suAlgebra n)) (e.symm_apply_apply (⟨X, hX⟩, ⟨u, hu⟩))

end LaszloCone

end
