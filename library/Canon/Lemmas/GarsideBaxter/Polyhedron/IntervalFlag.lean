import Canon.Lemmas.GarsideBaxter.Polyhedron.Flag
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalCover

/-!
# The chains of the interval complex form a flag complex

When the image of an interval in a group remembers the products of the Coxeter group, the complex
of chains of its simplices is the flag complex of the image: pairwise simple vertices, listed by
degree, form a chain.

* `GarsideBaxter.Polyhedron.intervalCover_eq_flag`: the equality of the two complexes.
* `GarsideBaxter.Polyhedron.intervalComplex_aspherical_of_flag`: asphericity from the flag complex.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {w : W} {φ : W → G} {deg : G → ℤ}

/-- The quotient of two vertices of a chain is the image of the block between them. -/
theorem IsGradedMap.inv_mul_chain (hφ : IsGradedMap cs w φ deg) {d : ℕ} {x : Fin d → W}
    (hx : IsIntervalSimplex cs w x) (g : G) {i j : Fin (d + 1)} (hij : i ≤ j) :
    (g * φ (Fin.partialProd x i))⁻¹ * (g * φ (Fin.partialProd x j)) ∈
      φ '' reflectionInterval cs w := by
  refine ⟨blockProd x i j, hx.blockProd_mem cs hij, ?_⟩
  rw [← hφ.inv_mul_partialProd hx hij]
  simp [mul_assoc]

/-- The vertices of a face of the flag complex of the image, listed by degree, form the chain of
a simplex. -/
theorem IsGradedMap.exists_chain (hφ : IsGradedMap cs w φ deg)
    (hprod : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c) (σ : Finset G)
    (hσ : σ ∈ (flag (φ '' reflectionInterval cs w)).faces) :
    ∃ (g : G) (d : ℕ) (x : Fin d → W), IsIntervalSimplex cs w x ∧
      (σ : Set G) = range fun j => g * φ (Fin.partialProd x j) := by
  classical
  induction σ using Finset.strongInduction with
  | _ σ ih =>
    obtain ⟨m, hm, hmax⟩ := σ.exists_max_image deg hσ.1
    rcases (σ.erase m).eq_empty_or_nonempty with he | hne
    · refine ⟨m, 0, Fin.elim0, ⟨fun i => i.elim0, ?_, by simp⟩, ?_⟩
      · simpa using one_mem_reflectionInterval cs w
      · rw [← Finset.insert_erase hm, he]
        simp [range_unique, hφ.map_one]
    obtain ⟨g, d, x, hx, hrange⟩ := ih _ (Finset.erase_ssubset hm)
      ((flag _).isRelLowerSet_faces hσ |>.2 (Finset.erase_subset _ _) hne)
    let v : Fin (d + 1) → G := fun j => g * φ (Fin.partialProd x j)
    have hv : ∀ j, v j ∈ σ.erase m := fun j => by
      rw [← Finset.mem_coe, hrange]
      exact mem_range_self j
    -- below the top vertex every quotient is simple in the increasing direction
    have key : ∀ j, ∃ c ∈ reflectionInterval cs w,
        φ c = (v j)⁻¹ * m ∧ deg m = deg (v j) + reflectionLength cs c := by
      intro j
      rcases hσ.2 _ (Finset.mem_of_mem_erase (hv j)) m hm with ⟨c, hc, he⟩ | ⟨c, hc, he⟩
      · refine ⟨c, hc, he, ?_⟩
        rw [← hφ.deg_map c hc, ← hφ.deg_mul, he, mul_inv_cancel_left]
      · have hd : deg (v j) = deg m + reflectionLength cs c := by
          rw [← hφ.deg_map c hc, ← hφ.deg_mul, he, mul_inv_cancel_left]
        have := hmax _ (Finset.mem_of_mem_erase (hv j))
        rw [eq_one_of_reflectionLength_eq_zero cs (by omega : reflectionLength cs c = 0),
          hφ.map_one, eq_comm, inv_mul_eq_one] at he
        exact absurd he.symm (Finset.ne_of_mem_erase (hv j))
    obtain ⟨c, hc, hφc, hdc⟩ := key 0
    obtain ⟨y, hy, hφy, hdy⟩ := key (Fin.last d)
    have hb : blockProd x 0 (Fin.last d) = Fin.partialProd x (Fin.last d) := by simp [blockProd]
    have hlast := hb ▸ hx.blockProd_mem cs (Fin.zero_le (Fin.last d))
    have hlen := hx.reflectionLength_blockProd cs (Fin.zero_le (Fin.last d))
    rw [Fin.partialSum_zero, add_zero, hb, partialSum_last] at hlen
    have hmul : Fin.partialProd x (Fin.last d) * y = c := by
      refine hprod _ hlast _ hy _ hc ?_
      rw [hφy, hφc]
      simp [v, hφ.map_one, mul_assoc]
    have hlenc : reflectionLength cs c =
        reflectionLength cs (Fin.partialProd x (Fin.last d)) + reflectionLength cs y := by
      have h1 : deg (v 0) = deg g := by simp [v, hφ.map_one]
      have h2 : deg (v (Fin.last d)) =
          deg g + reflectionLength cs (Fin.partialProd x (Fin.last d)) := by
        rw [hφ.deg_mul, hφ.deg_map _ hlast]
      omega
    have hy1 : y ≠ 1 := by
      rintro rfl
      rw [hφ.map_one, eq_comm, inv_mul_eq_one] at hφy
      exact Finset.ne_of_mem_erase (hv (Fin.last d)) hφy
    have hP : ∀ j : Fin (d + 1),
        Fin.partialProd (Fin.snoc x y : Fin (d + 1) → W) j.castSucc = Fin.partialProd x j := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ i ih =>
        rw [← Fin.succ_castSucc, Fin.partialProd_succ, ih, Fin.snoc_castSucc, Fin.partialProd_succ]
    have htop : Fin.partialProd (Fin.snoc x y : Fin (d + 1) → W) (Fin.last (d + 1)) = c := by
      rw [← Fin.succ_last, Fin.partialProd_succ, hP, Fin.snoc_last, hmul]
    refine ⟨g, d + 1, Fin.snoc x y, ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using ⟨hy1, hy⟩
      | cast i => simpa using hx.1 i
    · rw [← partialProd_last, htop]
      exact hc
    · rw [← partialProd_last, htop, hlenc, hlen, Fin.sum_univ_castSucc]
      simp
    · have hmg : g * φ c = m := by rw [hφc]; simp [v, hφ.map_one]
      rw [← Finset.insert_erase hm, Finset.coe_insert, hrange]
      ext k
      simp only [mem_insert_iff, mem_range, Fin.exists_fin_succ', hP, htop, hmg]
      tauto

/-- The complex of chains is the flag complex of the image of the interval. -/
theorem intervalCover_eq_flag (hφ : IsGradedMap cs w φ deg)
    (hprod : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c) :
    intervalCover cs w φ = flag (φ '' reflectionInterval cs w) := by
  refine le_antisymm ?_ fun σ hσ => mem_generated (hφ.exists_chain hprod σ hσ) hσ.1
  rintro σ ⟨hne, τ, ⟨g, d, x, hx, hτ⟩, hστ⟩
  refine ⟨hne, fun a ha b hb => ?_⟩
  obtain ⟨i, rfl⟩ : a ∈ range fun j => g * φ (Fin.partialProd x j) := hτ ▸ hστ ha
  obtain ⟨j, rfl⟩ : b ∈ range fun j => g * φ (Fin.partialProd x j) := hτ ▸ hστ hb
  exact (le_total i j).imp (hφ.inv_mul_chain hx g) (hφ.inv_mul_chain hx g)

/-- The interval complex is aspherical when the flag complex of the image of the interval is
finitely null. -/
theorem intervalComplex_aspherical_of_flag (hφ : IsGradedMap cs w φ deg)
    (hprod : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c)
    (h : IsFinitelyNull (flag (φ '' reflectionInterval cs w))) :
    PathConnectedSpace (IntervalComplex cs w) ∧
      ∀ x : IntervalComplex cs w, ∀ n ≥ 2, Subsingleton (π_ n (IntervalComplex cs w) x) :=
  intervalComplex_aspherical_of_isFinitelyNull hφ (intervalCover_eq_flag hφ hprod ▸ h)

end GarsideBaxter.Polyhedron
