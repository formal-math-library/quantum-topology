import Canon.Homfly.SkeinAlgebra
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Hecke.Words

/-!
# From the Hecke algebra onto the skein algebra of braids, over any commutative ring

For a unit `x` and any `z` in a commutative ring, the classes of the Artin generators in the skein
algebra `x⁻¹ σ - x σ⁻¹ = z` satisfy `σ ^ 2 = x z σ + x ^ 2`, so `T i ↦ σ i` is an algebra map from
the Hecke algebra with this quadratic relation (`Homfly.SkeinAlgebra.ofHecke`).  It is onto
(`Homfly.SkeinAlgebra.ofHecke_surjective`), and it sends the words `cw m p` to the classes of the
positive cycles `σ p ⋯ σ (m - 1)` (`Homfly.SkeinAlgebra.ofHecke_cw`).
-/

namespace Homfly

namespace SkeinAlgebra

variable {R : Type*} [CommRing R] (x : Rˣ) (z : R) {n : ℕ}

/-- The skein relation for the class of an Artin generator. -/
theorem skein_σ (i : Fin (n - 1)) :
    ((x⁻¹ : Rˣ) : R) • (ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i) :
        SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n) -
      (x : R) • ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i)⁻¹ =
      z • (1 : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n) := by
  have h := RingQuot.mkAlgHom_rel R (s := skeinRel R ((x⁻¹ : Rˣ) : R) z n) ⟨i, rfl, rfl⟩
  rw [Ring.inverse_unit, inv_inv, map_sub, map_smul, map_smul, map_smul,
    map_one (MonoidAlgebra.of R _), map_one] at h
  exact h

/-- The quadratic relation for the class of an Artin generator. -/
theorem σ_mul_self (i : Fin (n - 1)) :
    (ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i) : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n) *
        ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i) =
      ((x : R) * z) • ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i) +
        algebraMap R _ ((x : R) ^ 2) := by
  have h := congrArg (fun y => (x : R) • (ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i) * y))
    (skein_σ x z i)
  simp only [mul_sub, mul_smul_comm, ← map_mul, mul_inv_cancel, map_one, smul_sub, smul_smul,
    mul_one, ← Units.val_mul, Units.val_one, one_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [← map_mul, h, Algebra.algebraMap_eq_smul_one, pow_two, Units.val_mul]

/-- The algebra map from the Hecke algebra with `T ^ 2 = x z T + x ^ 2` that sends `T i` to the
class of `σ i`. -/
noncomputable def ofHecke (n : ℕ) :
    HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) n →ₐ[R] SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n :=
  HeckeAlgebraB.lift _ _ (fun i => ofBraid _ _ (Braid.BraidGroup.σ i)) (σ_mul_self x z)
    (fun i j h => by
      simp only [← map_mul]
      rw [Braid.BraidGroup.σ_braid h.symm])
    (fun i j h => by simp only [← map_mul]; rw [Braid.BraidGroup.σ_comm h])

/-- The image of a generator. -/
theorem ofHecke_T (i : Fin (n - 1)) :
    ofHecke x z n (HeckeAlgebraB.T _ _ i) = ofBraid _ _ (Braid.BraidGroup.σ i) :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- Every braid class is in the image. -/
theorem ofBraid_mem_range_ofHecke (β : Braid.BraidGroup n) :
    ofBraid ((x⁻¹ : Rˣ) : R) z β ∈ (ofHecke x z n).range := by
  have hσ : ∀ i : Fin (n - 1), ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i) ∈
      (ofHecke x z n).range := fun i => ⟨_, ofHecke_T x z i⟩
  have hσ' : ∀ i : Fin (n - 1), ofBraid ((x⁻¹ : Rˣ) : R) z (Braid.BraidGroup.σ i)⁻¹ ∈
      (ofHecke x z n).range := by
    intro i
    have h := congrArg (fun y => ((x⁻¹ : Rˣ) : R) • y) (skein_σ x z i)
    simp only [smul_sub, smul_smul, Units.inv_mul, one_smul] at h
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at h
    rw [← h]
    exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (hσ i) _)
      (Subalgebra.smul_mem _ (one_mem _) _)
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n))) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hβ using Subgroup.closure_induction'' with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hσ i
  | inv_mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hσ' i
  | one => rw [map_one]; exact one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The map from the Hecke algebra is onto. -/
theorem ofHecke_surjective (n : ℕ) : Function.Surjective (ofHecke x z n) := by
  intro y
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (skeinRel R ((x⁻¹ : Rˣ) : R) z n) y
  induction u using MonoidAlgebra.induction_on with
  | of β => exact ofBraid_mem_range_ofHecke x z β
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]; rfl⟩
  | smul c u hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨c • a, by rw [map_smul, map_smul, ha]; rfl⟩

/-- The homomorphism that reads a braid on `m` strands as a braid on `n ≥ m` strands, every
generator keeping its index. -/
def castBraid {m n : ℕ} (h : m ≤ n) : Braid.BraidGroup m →* Braid.BraidGroup n :=
  Braid.BraidGroup.lift (fun i => Braid.BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun _ _ hij => Braid.BraidGroup.σ_comm hij) (fun _ _ hij => Braid.BraidGroup.σ_braid hij)

/-- The positive cycle `σ p ⋯ σ (m - 1)` of the strands from `p` to `m`. -/
def cycleBraid (m p : ℕ) : Braid.BraidGroup (m + 1) :=
  (((List.finRange m).drop p).map (Braid.BraidGroup.σ (n := m + 1))).prod

/-- The algebra map that adds straight strands after the last one; `Homfly.SkeinAlgebra.incl` is
the same map over a field. -/
noncomputable def castHom {m n : ℕ} (h : m ≤ n) :
    SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z m →ₐ[R] SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ ((ofBraid _ _).comp (castBraid h)), by
    rintro _ _ ⟨i, rfl, rfl⟩
    simp only [map_sub, map_smul, MonoidAlgebra.lift_of, MonoidHom.comp_apply, map_inv, castBraid,
      Braid.BraidGroup.lift_σ, Ring.inverse_unit, inv_inv, map_one]
    exact skein_σ x z _⟩

/-- The image of a braid under the map that adds strands. -/
theorem castHom_ofBraid {m n : ℕ} (h : m ≤ n) (β : Braid.BraidGroup m) :
    castHom x z h (ofBraid _ _ β) = ofBraid _ _ (castBraid h β) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- The map from the Hecke algebra commutes with the maps that add strands. -/
theorem ofHecke_incl {m n : ℕ} (h : m ≤ n)
    (y : HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) m) :
    ofHecke x z n (HeckeAlgebraB.incl _ _ h y) = castHom x z h (ofHecke x z m y) := by
  have e : (ofHecke x z n).comp (HeckeAlgebraB.incl _ _ h) =
      (castHom x z h).comp (ofHecke x z m) :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, HeckeAlgebraB.incl_T, ofHecke_T, ofHecke_T,
        castHom_ofBraid, castBraid, Braid.BraidGroup.lift_σ]
  exact DFunLike.congr_fun e y

/-- The word `cw m p` goes to the positive cycle. -/
theorem ofHecke_cw (m p : ℕ) :
    ofHecke x z (m + 1) (HeckeAlgebraB.Induced.cw m p) = ofBraid _ _ (cycleBraid m p) := by
  have e : List.range' p (m - p) = ((List.finRange m).drop p).map Fin.val := by
    rw [List.map_drop, List.map_coe_finRange_eq_range, List.range_eq_range', List.drop_range']
    simp
  rw [HeckeAlgebraB.Induced.cw, cycleBraid, e, List.map_map, map_list_prod, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, HeckeAlgebraB.Induced.gen_of_lt i.isLt, Fin.eta, ofHecke_T]

/-- Two linear maps on the skein algebra agree as soon as they agree on braids. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n →ₗ[R] M}
    (h : ∀ β, f (ofBraid _ _ β) = g (ofBraid _ _ β)) : f = g := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (skeinRel R ((x⁻¹ : Rˣ) : R) z n) y
  induction u using MonoidAlgebra.induction_on with
  | of β => exact h β
  | add u v hu hv => rw [map_add]; exact (map_add f _ _).trans ((congrArg₂ _ hu hv).trans (map_add g _ _).symm)
  | smul c u hu => rw [map_smul]; exact (map_smul f c _).trans ((congrArg _ hu).trans (map_smul g c _).symm)

end SkeinAlgebra

end Homfly
