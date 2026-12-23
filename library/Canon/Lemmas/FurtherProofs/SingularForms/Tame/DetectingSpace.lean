/-
Banach spaces of tame perturbations with a dense sequence of cylinder functions.
-/
import Canon.Lemmas.InstantonFloer.TameSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.DenseTerms
import Canon.Lemmas.FurtherProofs.SingularCube.PairTerms
import Canon.Lemmas.FurtherProofs.SingularForms.PartCylinders
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Dense spaces of tame perturbations

Finitely many Banach spaces of tame perturbations are parts of one.  So finitely many tame
perturbations of singular connections lie in one such space, whose cylinder functions are dense
among all cylinder functions over the complement of the link.

## Main results

* `SingularInstanton.exists_isTameSpace_prod`: finitely many spaces of tame perturbations.
* `FurtherProofs.Orbifold.IsSphere.exists_isTameSpace_areDense`: a space with a dense sequence.
-/

open scoped Manifold Quaternion
open Function Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace SingularInstanton

/-- **Finitely many Banach spaces of tame perturbations** are parts of one. -/
theorem exists_isTameSpace_prod {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {ι : Type*} [Finite ι]
    [Nonempty ι] {F : ι → ℕ → Form → ℝ} {C : ι → ℕ → ℝ}
    (h : ∀ i, IsTameSpace V G A₀ (F i) (C i)) : ∃ e : ℕ ≃ ι × ℕ,
      IsTameSpace V G A₀ (fun k => F (e k).1 (e k).2) fun k => C (e k).1 (e k).2 := by
  obtain ⟨N, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  have : NeZero N := ⟨fun h => (h ▸ ε (Classical.arbitrary ι)).elim0⟩
  let e : ℕ ≃ ι × ℕ := (Nat.divModEquiv N).trans
    ((Equiv.prodComm _ _).trans (ε.symm.prodCongr (.refl ℕ)))
  have he (k : ℕ) : (k : ℝ) ≤ N * (1 + (e k).2) := by
    have h1 := Nat.lt_mul_div_succ k (NeZero.pos N)
    rw [add_comm] at h1
    exact_mod_cast h1.le
  choose hC l q g μ hq hs using h
  refine ⟨e, fun k => hC _ _, _, fun k => q (e k).1 (e k).2, fun k => g (e k).1 (e k).2,
    fun k => μ (e k).1 (e k).2, fun k => hq _ _, fun m => ?_⟩
  choose s hs1 hs2 using fun i => hs i m
  refine ⟨fun k => s (e k).1 (e k).2, fun k => hs1 _ _, fun n => ?_⟩
  choose K hK using fun i => hs2 i n
  choose L hL using fun i => hs2 i 0
  obtain ⟨M, hM⟩ := (finite_range fun i => N ^ n * (2 ^ (n - 1) * (L i + K i))).bddAbove
  refine ⟨M, fun k => ?_⟩
  set i := (e k).1
  set j := (e k).2
  have h0 : 0 ≤ s i j := (Nat.cast_nonneg _).trans (hs1 i j).1
  have hN : (1 : ℝ) ≤ N := mod_cast NeZero.pos N
  calc (k + s i j) ^ n ≤ (N * (1 + (j + s i j))) ^ n := by
        refine pow_le_pow_left₀ (add_nonneg k.cast_nonneg h0) ?_ n
        nlinarith [he k]
    _ = N ^ n * (1 + (j + s i j)) ^ n := mul_pow _ _ _
    _ ≤ N ^ n * (2 ^ (n - 1) * (1 ^ n + (j + s i j) ^ n)) := by
        gcongr
        exact add_pow_le zero_le_one (add_nonneg j.cast_nonneg h0) n
    _ ≤ N ^ n * (2 ^ (n - 1) * (L i * C i j + K i * C i j)) := by
        gcongr
        exacts [by simpa using hL i j, hK i j]
    _ = N ^ n * (2 ^ (n - 1) * (L i + K i)) * C i j := by ring
    _ ≤ M * C i j := mul_le_mul_of_nonneg_right (hM (mem_range_self i)) (hC i j).le

end SingularInstanton

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace RegularPart SingularInstanton SingularCube

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [CompactSpace (Cover (𝓡 3) X)] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {n : ℕ}
  {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram} {A₀ : Form}
  {r : X → ℍ[ℝ]} {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o}

/-- **Tame perturbations lie in a Banach space with a dense sequence** of cylinder functions over
the complement of the link. -/
theorem exists_isTameSpace_areDense (h : IsSphere Γ.complement G A₀ R F r)
    (hU : ∀ x, x ∈ U ↔ r x.1 ∈ Γ.complement)
    (he : F.IsPart e fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) (hG : IsOrbifoldMetric Γ G)
    (hA : IsSingularModel Γ A₀) {ι : Type*} [Finite ι] {f : ι → Form → ℝ}
    (hf : ∀ i, IsTame Γ.complement G A₀ (f i)) :
    ∃ (Φ : ℕ → Form → ℝ) (C : ℕ → ℝ) (x : ι → SumSpace), IsTameSpace Γ.complement G A₀ Φ C ∧
      (∀ i, ∀ B ∈ configurationSpace Γ.complement G A₀, ∑' k, x i k / C k * Φ k B = f i B) ∧
      ∀ P : ℕ → SliceTerm F, (∀ k, ∀ B ∈ configurationSpace Γ.complement G A₀,
        (P k).function (toForm Γ.complement R r F (B - A₀)) = Φ k B) →
          SliceTerm.AreDense e (fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) P := by
  -- the dense sequence gives a space
  obtain ⟨D, P₀, hP₀, hd⟩ := he.exists_areDense
  let Φ₀ (i : ℕ) : Form → ℝ :=
    cylinderFunctional (fun j t y => r ((D i).q j t y).1.1) (D i).h (D i).μ
  obtain ⟨C₀, hC₀⟩ := exists_forall_isTameSpace hG hA (F := Φ₀) fun i =>
      ⟨_, _, _, _, h.isCylinder_of_cylinderData hU (D i), by
        obtain ⟨η, hη, h1⟩ := (D i).base_q
        exact ⟨η, hη, fun j k t y ht hy => by rw [h1 j k t y ht hy]⟩, rfl⟩
  choose Φ C hΦ π hπ hf using fun i => (hf i).2
  obtain ⟨e', he'⟩ := exists_isTameSpace_prod (ι := Option ι) (F := fun i => i.elim Φ₀ Φ)
    (C := fun i => i.elim C₀ C) fun i => i.rec (hC₀ C₀ fun _ => le_rfl) hΦ
  have hi (i : ι) : Injective fun k : ℕ => e'.symm (some i, k) :=
    e'.symm.injective.comp (Prod.mk_right_injective _)
  let x (i : ι) (k : ℕ) : ℝ := extend (fun k => e'.symm (some i, k)) (fun k => C i k * π i k) 0 k
  have hx (i : ι) (k : ℕ) : x i (e'.symm (some i, k)) = C i k * π i k := (hi i).extend_apply _ _ k
  have hx0 (i : ι) {k : ℕ} (hk : k ∉ range fun k => e'.symm (some i, k)) : x i k = 0 :=
    extend_apply' _ _ k hk
  refine ⟨_, _, fun i => ⟨x i, ?_⟩, he', fun i B hB => ?_, fun P hP => hd.of_function fun k => ?_⟩
  · refine memℓp_gen ((hi i).summable_iff (fun k hk => ?_)|>.1 ((hπ i).congr fun k => ?_))
    · simp [hx0 i hk]
    · simp [hx, abs_mul, abs_of_pos ((hΦ i).1 k)]
  · rw [hf i B hB, ← (hi i).tsum_eq fun k hk => by_contra fun h1 => hk (by simp [hx0 i h1])]
    refine tsum_congr fun k => ?_
    simp [hx, ((hΦ i).1 k).ne']
  · refine ⟨e'.symm (none, k), fun A hA => ?_⟩
    have h1 := hP (e'.symm (none, k)) _ (h.add_ofForm_mem hA)
    have h2 := h.eval_eq_cylinderFunctional hU he (D k) (A₀ + ofForm Γ.complement R r A)
    rw [add_sub_cancel_left, h.toForm_ofForm hA] at h1 h2
    rw [h1, (hP₀ k).2 A hA, h2, e'.apply_symm_apply]
    rfl

end FurtherProofs.Orbifold.IsSphere
