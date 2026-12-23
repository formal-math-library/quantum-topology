import Canon.Lemmas.FurtherNotions.ClusterLaurent.DiscForm
import Canon.Lemmas.FurtherNotions.ClusterLaurent.Run
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular

/-!
# The image of the Drinfeld double is universally Laurent

The sums along the paths of the `D_n`-quiver and the monomials of whole paths are Laurent
polynomials in the coordinates after each mutation at a mutable vertex: for a vertex of the path the
summands that end just before it and at it form one binomial, and the others are kept. So by the
Laurent phenomenon the image of the Drinfeld double of the quantum Borel subalgebra consists of
universally Laurent elements.

## Main results

* `pathImage_mem_regular`: the sums along the paths.
* `map_mem_laurent`: the image of the Drinfeld double.
-/

open Skein Cluster QuantumGroup QuantumGroup.ClusterRealisation

namespace FurtherNotions.ClusterLaurent

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The whole path is orthogonal to the mutable vertices. -/
theorem form_full_vertex (s : Bool) (i : Fin n) {m : DiscVertex n} (hm : 0 < m.point.x) :
    quiverForm (discMatrix n) (pathExponent s i (2 * (i : ℕ) + 3)) (Pi.single m 1) = 0 := by
  by_cases hoff : ∀ l, pathVertex s i l ≠ m
  · exact (form_piece_vertex_nonneg s i le_rfl hm hoff).2 rfl
  · push Not at hoff
    obtain ⟨l, rfl⟩ := hoff
    have := pos_of_pathVertex hm
    rw [form_piece_pathVertex s i (J := 2 * i + 2) (l := l) le_rfl this.1 this.2]
    exact if_neg (by omega)

/-- A monomial orthogonal to a mutable vertex is regular there. -/
theorem e_mem_regular_of_orthogonal
    (hq : ∀ m : ℕ, 0 < m → ((v : k) ^ 2) ^ (2 * m) ≠ 1) {a : DiscVertex n → ℤ} {m : DiscVertex n}
    (h : quiverForm (discMatrix n) a (Pi.single m 1) = 0) :
    QuantumTorus.e v (quiverForm (discMatrix n)) a ∈ regular v (quiverForm (discMatrix n))
      (Pi.evalAddMonoidHom _ m) (Pi.single m 1) :=
  e_mem_regular (fun a b => form_discMatrix_swap a b) hq (by simp) (m := 0) (by simpa using h)

/-- The sum along a path is regular at every mutable vertex. -/
theorem pathImage_mem_regular (hq : ∀ m : ℕ, 0 < m → ((v : k) ^ 2) ^ (2 * m) ≠ 1) (s : Bool)
    (i : Fin n) {m : DiscVertex n} (hm : 0 < m.point.x) :
    pathImage v s i ∈ regular v (quiverForm (discMatrix n)) (Pi.evalAddMonoidHom _ m)
      (Pi.single m 1) := by
  rw [pathImage]
  by_cases hoff : ∀ l, pathVertex s i l ≠ m
  · refine sum_mem fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
    obtain ⟨c, hc⟩ := (form_piece_vertex_nonneg s i (J := J) (by omega) hm hoff).1
    exact e_mem_regular (fun a b => form_discMatrix_swap a b) hq (by simp) hc
  · push Not at hoff
    obtain ⟨l, rfl⟩ := hoff
    obtain ⟨hl0, hl⟩ := pos_of_pathVertex hm
    have hl1 : (l : ℕ) + 1 ∈ (Finset.Icc 1 (2 * (i : ℕ) + 2)).erase l :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨hl0, hl.le⟩ : (l : ℕ) ∈ _),
      ← Finset.add_sum_erase _ _ hl1, ← add_assoc]
    refine add_mem ?_ (sum_mem fun j hj => ?_)
    · rw [pathExponent_succ s i l.isLt]
      refine e_add_e_mem_regular (fun a b => form_discMatrix_swap a b) hq (by simp) ?_
      obtain ⟨J, hJ⟩ : ∃ J, (l : ℕ) = J + 1 := ⟨l - 1, by omega⟩
      rw [hJ, form_piece_pathVertex s i (J := J) (l := l) (by omega) hl0 hl]
      exact if_pos (Or.inl hJ.symm)
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
      obtain ⟨h5, h6⟩ := Finset.mem_Icc.1 h4
      obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
      refine e_mem_regular_of_orthogonal hq ?_
      rw [form_piece_pathVertex s i (J := J) (l := l) (by omega) hl0 hl]
      exact if_neg (by omega)

/-- An invertible monomial orthogonal to a mutable vertex has a regular inverse. -/
theorem inv_mem_regular (hq : ∀ m : ℕ, 0 < m → ((v : k) ^ 2) ^ (2 * m) ≠ 1)
    {a : DiscVertex n → ℤ} {m : DiscVertex n}
    (h : quiverForm (discMatrix n) a (Pi.single m 1) = 0) {x : DiscTorus k v n}
    (hx : x * QuantumTorus.e v (quiverForm (discMatrix n)) a = 1) :
    x ∈ regular v (quiverForm (discMatrix n)) (Pi.evalAddMonoidHom _ m) (Pi.single m 1) := by
  have h1 : x = ((v ^ quiverForm (discMatrix n) a a : kˣ) : k) •
      QuantumTorus.e v (quiverForm (discMatrix n)) (-a) := by
    refine left_inv_eq_right_inv hx ?_
    rw [mul_smul_comm, QuantumTorus.e_mul_e_neg, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  rw [h1]
  exact Subalgebra.smul_mem _ (e_mem_regular_of_orthogonal hq (by
    rw [map_neg, AddMonoidHom.neg_apply, h, neg_zero])) _

/-- The values of the Schrader–Shapiro map are regular at every mutable vertex. -/
theorem map_mem_regular_disc (hq : ∀ m : ℕ, 0 < m → ((v : k) ^ 2) ^ (2 * m) ≠ 1)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) {m : DiscVertex n} (hm : 0 < m.point.x)
    (x : BorelDouble k (v ^ 2) n) :
    ι x ∈ regular v (quiverForm (discMatrix n)) (Pi.evalAddMonoidHom _ m) (Pi.single m 1) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (BorelDouble.Rel k (v ^ 2) n) x
  have hK : ∀ i, quiverForm (discMatrix n) (exponentK i) (Pi.single m 1) = 0 := fun i =>
    form_full_vertex _ _ hm
  have hK' : ∀ i, quiverForm (discMatrix n) (exponentK' i) (Pi.single m 1) = 0 := fun i =>
    form_full_vertex _ _ hm
  have hmul : ∀ a b : FreeAlgebra k (BorelDouble.Gen n), BorelDouble.Rel k (v ^ 2) n (a * b) 1 →
      ι (BorelDouble.mk k (v ^ 2) n a) * ι (BorelDouble.mk k (v ^ 2) n b) = 1 := fun a b h => by
    rw [← map_mul, ← map_mul, BorelDouble.mk_eq_of_rel h, map_one, map_one]
  change ι (BorelDouble.mk k (v ^ 2) n a) ∈ _
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    rcases g with i | i | i | i | i | i
    · exact (hι i).1 ▸ pathImage_mem_regular hq false i hm
    · exact (hι i).2.1 ▸ neg_mem (pathImage_mem_regular hq true i.rev hm)
    · exact (hι i).2.2.1 ▸ e_mem_regular_of_orthogonal hq (hK i)
    · refine inv_mem_regular hq (hK i) ?_
      have h := hmul _ _ (BorelDouble.Rel.Kinv_K i)
      rwa [show ι (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k (.K i))) = imageK v i from
        (hι i).2.2.1] at h
    · exact (hι i).2.2.2 ▸ e_mem_regular_of_orthogonal hq (hK' i)
    · refine inv_mem_regular hq (hK' i) ?_
      have h := hmul _ _ (BorelDouble.Rel.K'inv_K' i)
      rwa [show ι (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k (.K' i))) = imageK' v i from
        (hι i).2.2.2] at h
  | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

/-- **The image of the Drinfeld double is universally Laurent.** In every division ring that
contains the quantum torus `D_n`, the values of the Schrader–Shapiro map are Laurent polynomials in
the quantum cluster coordinates after every sequence of mutations at mutable vertices. -/
theorem map_mem_laurent {D : Type*} [DivisionRing D] [Algebra k D]
    (hq : ∀ m : ℕ, 0 < m → ((v : k) ^ 2) ^ (2 * m) ≠ 1)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i)
    {ρ : DiscTorus k v n →ₐ[k] D} (hρ : Function.Injective ρ) (ks : List (DiscVertex n))
    (hks : ∀ a ∈ ks, 0 < a.point.x) (x : BorelDouble k (v ^ 2) n) :
    ρ (ι x) ∈ laurent k (coordinatesAlong (algebraMap k D ((v ^ 2 : kˣ) : k))
      (fun a b => (discMatrix n b a : ℚ) / 2) (fun a => ρ (DiscTorus.monomial v (Pi.single a 1)))
      ks) := by
  have hω : ∀ a b, quiverForm (discMatrix n) b a = -quiverForm (discMatrix n) a b :=
    fun a b => form_discMatrix_swap a b
  have hε : ∀ i i', (quiverForm (discMatrix n) (Pi.single i 1) (Pi.single i' 1) : ℚ) =
      2 * ((discMatrix n i i' : ℚ) / 2) := fun i i' => by
    have : quiverForm (discMatrix n) (Pi.single i 1) (Pi.single i' 1) = discMatrix n i i' := by
      simp [quiverForm_apply, Pi.single_apply]
    rw [this, mul_div_cancel₀ _ two_ne_zero]
  have hS : ∀ j ∈ {a : DiscVertex n | 0 < a.point.x}, ∀ i, ∃ e : ℤ,
      (discMatrix n i j : ℚ) / 2 = e := fun j hj i => by
    obtain ⟨e, he⟩ := discMatrix_even i hj
    exact ⟨e, by rw [he]; push_cast; ring⟩
  exact mem_laurent_coordinatesAlong hq (S := {a : DiscVertex n | 0 < a.point.x}) ks hks
    ⟨_, ρ, hρ, hω, hε, fun _ => rfl⟩ hS ((mem_laurent_iff ρ fun _ => rfl).2 ⟨_, rfl⟩) fun j hj =>
      (mem_laurent_mutation_iff hω hq hρ hε (fun _ => rfl) (hS j hj) _).2
        (map_mem_regular_disc hq ι hι hj x)

/-- Over `ℚ(v)` the element `v` is not a root of unity. -/
theorem ratFunc_pow_ne_one {v : (RatFunc ℚ)ˣ} (hv : (v : RatFunc ℚ) = RatFunc.X) (m : ℕ)
    (hm : 0 < m) : ((v : RatFunc ℚ) ^ 2) ^ (2 * m) ≠ 1 := by
  intro h
  rw [hv, ← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
  have h' := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h'
  omega

end FurtherNotions.ClusterLaurent
