import Canon.Lemmas.GroupRing.ConeSeries.Separation
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Pi

/-!
# Expansions of fractions in a cone

The group algebra of `G` acts on formal series on `G` by translations.  For a level
`φ : G →+ ℤ` which vanishes on none of `g₁, …, gₙ` there is exactly one series `f`, finite below
for `φ`, with `(g₁ - 1) ⋯ (gₙ - 1) f = x`: the expansion of the fraction `x / ∏ (gᵢ - 1)`.  It
depends only on the signs of the `φ gᵢ`, so it is the same for all levels of a chamber, and its
push-forwards are the expansions of the images of the fraction.
-/

open AddMonoidAlgebra

namespace GroupRing

variable {G H R : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing R]

/-- The action of the group algebra on formal series by translations. -/
noncomputable def seriesAction : AddMonoidAlgebra R G →ₐ[R] Module.End R (G → R) :=
  AddMonoidAlgebra.lift R (Module.End R (G → R)) G
    { toFun := fun a => LinearMap.funLeft R R fun h => h - a.toAdd
      map_one' := LinearMap.ext fun f => funext fun h => by simp [LinearMap.funLeft_apply]
      map_mul' := fun a b => LinearMap.ext fun f => funext fun h => by
        simp [LinearMap.funLeft_apply, sub_sub] }

@[simp]
theorem seriesAction_single (a : G) (r : R) (f : G → R) (h : G) :
    seriesAction (AddMonoidAlgebra.single a r) f h = r * f (h - a) := by
  simp [seriesAction, LinearMap.funLeft_apply]

theorem seriesAction_single_sub_one (g : G) (f : G → R) (h : G) :
    seriesAction (AddMonoidAlgebra.single g 1 - 1) f h = f (h - g) - f h := by
  simp

/-- The action on a series of finite support is multiplication in the group algebra. -/
theorem seriesAction_coeff (x y : AddMonoidAlgebra R G) :
    seriesAction x ⇑y.coeff = ⇑(x * y).coeff := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx', add_mul]
  | single a r =>
    funext h
    rw [seriesAction_single, AddMonoidAlgebra.coeff_single_mul_apply]
    congr 2
    abel

theorem IsFiniteBelow.seriesAction {φ : G →+ ℤ} {f : G → R} (hf : IsFiniteBelow φ f)
    (x : AddMonoidAlgebra R G) : IsFiniteBelow φ (seriesAction x f) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simpa using isFiniteBelow_zero (R := R) φ
  | add x x' hx hx' =>
    rw [map_add]
    exact hx.add hx'
  | single a r =>
    refine fun k => ((hf (k - φ a)).image (· + a)).subset fun h hh => ⟨h - a, ⟨?_, ?_⟩, by simp⟩
    · intro h0
      exact hh.1 (by rw [seriesAction_single, h0, mul_zero])
    · rw [map_sub]
      linarith [hh.2]

/-- Push-forward commutes with the action of the group algebra. -/
theorem mapSeries_seriesAction {π : G →+ H} {ψ : H →+ ℤ} {f : G → R}
    (hf : IsFiniteBelow (ψ.comp π) f) (x : AddMonoidAlgebra R G) :
    mapSeries π (seriesAction x f) =
      seriesAction (AddMonoidAlgebra.mapDomain π x) (mapSeries π f) := by
  have hfin : ∀ y b, (Function.support (seriesAction y f) ∩ π ⁻¹' {b}).Finite := fun y b =>
    (hf.seriesAction y).finite_fibre_of_factor (π := π) (ψ := ψ) b
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [mapSeries_zero]
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, mapSeries_add (hfin x) (hfin x'), hx, hx',
      AddMonoidAlgebra.mapDomain_add, map_add, LinearMap.add_apply]
  | single a r =>
    funext b
    have hs := hf.finite_fibre_of_factor (π := π) (ψ := ψ) (b - π a)
    rw [AddMonoidAlgebra.mapDomain_single, seriesAction_single,
      mapSeries_eq_sum hs.toFinset (fun c hc hcb => hs.mem_toFinset.2 ⟨hc, hcb⟩)
        (fun c hc => (hs.mem_toFinset.1 hc).2),
      mapSeries_eq_sum (hs.toFinset.map (Equiv.addRight a).toEmbedding) ?_ ?_,
      Finset.sum_map, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun c _ => by simp
    · intro h hh hhb
      refine Finset.mem_map.2 ⟨h - a, hs.mem_toFinset.2 ⟨fun h0 => hh ?_, ?_⟩, by simp⟩
      · rw [seriesAction_single, h0, mul_zero]
      · show π (h - a) = b - π a
        rw [map_sub, hhb]
    · intro h hh
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hh
      have hcb : π c = b - π a := (hs.mem_toFinset.1 hc).2
      simp [hcb]

omit [AddCommGroup G] [AddCommGroup H] in
/-- The push-forward of a series of finite support is the image in the group algebra. -/
theorem mapSeries_coeff (π : G → H) (x : AddMonoidAlgebra R G) :
    mapSeries π ⇑x.coeff = ⇑(AddMonoidAlgebra.mapDomain π x).coeff := by
  classical
  funext b
  rw [mapSeries_eq_sum {a ∈ x.coeff.support | π a = b}
    (fun a ha hb => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 ha, hb⟩)
    (fun a ha => (Finset.mem_filter.1 ha).2)]
  simp [AddMonoidAlgebra.mapDomain, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Finset.sum_filter]

section Cancel

variable {φ : G →+ ℤ} {f f' : G → R}

/-- A series which is finite below for `φ` and killed by `g - 1`, `φ g ≠ 0`, is zero. -/
theorem eq_zero_of_seriesAction_single_sub_one {g : G} (hg : φ g ≠ 0) (hf : IsFiniteBelow φ f)
    (h : seriesAction (AddMonoidAlgebra.single g 1 - 1) f = 0) : f = 0 := by
  have hper : ∀ a, f (a - g) = f a := fun a => by
    have := congrFun h a
    rwa [seriesAction_single_sub_one, Pi.zero_apply, sub_eq_zero] at this
  have hperN : ∀ (n : ℕ) (a : G), f (a - n • g) = f a ∧ f (a + n • g) = f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun a => ⟨?_, ?_⟩
      · rw [succ_nsmul, ← sub_sub, hper, (ih a).1]
      · rw [← hper, succ_nsmul, ← add_assoc, add_sub_cancel_right, (ih a).2]
  funext a
  by_contra ha
  rw [Pi.zero_apply] at ha
  rcases hg.lt_or_gt with hlt | hgt
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a + n • g) ?_ ?_ (hf (φ a))
    · intro m n hmn
      have := congrArg φ (add_left_cancel hmn)
      simpa [hlt.ne] using this
    · intro n
      refine ⟨by rw [(hperN n a).2]; exact ha, ?_⟩
      simp only [map_add, map_nsmul, nsmul_eq_mul]
      nlinarith [mul_nonneg (Int.natCast_nonneg n) (neg_nonneg.2 hlt.le)]
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a - n • g) ?_ ?_ (hf (φ a))
    · intro m n hmn
      have := congrArg φ (sub_right_injective hmn)
      simpa [hgt.ne'] using this
    · intro n
      refine ⟨by rw [(hperN n a).1]; exact ha, ?_⟩
      simp only [map_sub, map_nsmul, nsmul_eq_mul]
      nlinarith [mul_nonneg (Int.natCast_nonneg n) hgt.le]

/-- Two series, finite below for `φ`, with the same product by `∏ (gᵢ - 1)`, where no `φ gᵢ`
vanishes, are equal: an expansion is unique. -/
theorem eq_of_seriesAction_prod_eq {ι : Type*} (s : Finset ι) {g : ι → G}
    (hg : ∀ i ∈ s, φ (g i) ≠ 0) (hf : IsFiniteBelow φ f) (hf' : IsFiniteBelow φ f')
    (h : seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (g i) 1 - 1)) f =
      seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (g i) 1 - 1)) f') : f = f' := by
  classical
  induction s using Finset.induction_on generalizing f f' with
  | empty => simpa using h
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h
    refine sub_eq_zero.1 (eq_zero_of_seriesAction_single_sub_one
      (hg i (Finset.mem_insert_self i s)) (hf.sub hf') ?_)
    rw [map_sub (seriesAction (AddMonoidAlgebra.single (g i) 1 - 1)), sub_eq_zero]
    exact ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (hf.seriesAction _)
      (hf'.seriesAction _) h

end Cancel

section Existence

variable {y : G → R} {g : G}

/-- The series `-∑ n, n g + y`, the solution of `(g - 1) f = y` expanded in the direction of
`g`. -/
private noncomputable def geometricSolution (g : G) (y : G → R) : G → R :=
  fun h => -∑ᶠ n : ℕ, y (h - n • g)

private theorem finite_support_geometric {φ : G →+ ℤ} (hg : 0 < φ g) (hy : IsFiniteBelow φ y)
    (h : G) : (Function.support fun n : ℕ => y (h - n • g)).Finite := by
  have hinj : Function.Injective fun n : ℕ => h - n • g := fun m n hmn => by
    have := congrArg φ (sub_right_injective hmn)
    simpa [hg.ne'] using this
  refine ((hy (φ h)).preimage hinj.injOn).subset fun n hn => ⟨hn, ?_⟩
  simp only [map_sub, map_nsmul, nsmul_eq_mul]
  nlinarith [mul_nonneg (Int.natCast_nonneg n) hg.le]

private theorem seriesAction_geometricSolution {φ : G →+ ℤ} (hg : 0 < φ g)
    (hy : IsFiniteBelow φ y) :
    seriesAction (AddMonoidAlgebra.single g 1 - 1) (geometricSolution g y) = y := by
  funext h
  obtain ⟨N, hN⟩ := (finite_support_geometric hg hy h).bddAbove
  obtain ⟨M, hM⟩ := (finite_support_geometric hg hy (h - g)).bddAbove
  have key : ∀ h' (K : ℕ), (∀ n, y (h' - n • g) ≠ 0 → n ≤ K) →
      ∑ᶠ n : ℕ, y (h' - n • g) = ∑ n ∈ Finset.range (K + 1), y (h' - n • g) := fun h' K hK =>
    finsum_eq_sum_of_support_subset _ fun n hn => by simpa using Nat.lt_succ_of_le (hK n hn)
  rw [seriesAction_single_sub_one, geometricSolution, geometricSolution,
    key h (N + M + 1) fun n hn => (hN hn).trans (by omega),
    key (h - g) (N + M) fun n hn => (hM hn).trans (by omega),
    Finset.sum_range_succ' (fun n : ℕ => y (h - n • g)) (N + M + 1)]
  simp [succ_nsmul', sub_sub]

private theorem isFiniteBelow_geometricSolution {φ : G →+ ℤ} (hg : 0 < φ g)
    (hy : IsFiniteBelow φ y) : IsFiniteBelow φ (geometricSolution g y) := by
  intro k
  obtain ⟨B, hB⟩ := hy.exists_lower_bound
  refine (((Set.finite_le_nat (k - B).toNat).prod (hy k)).image
    fun p => p.2 + p.1 • g).subset fun h hh => ?_
  obtain ⟨n, hn⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
    (f := fun n : ℕ => y (h - n • g)) (by simpa [geometricSolution] using hh.1)
  refine ⟨(n, h - n • g), ⟨?_, hn.2, ?_⟩, by simp⟩
  · have h1 := hB _ hn.2
    simp only [map_sub, map_nsmul, nsmul_eq_mul] at h1
    have h2 : (n : ℤ) ≤ n * φ g := le_mul_of_one_le_right (by positivity) hg
    have h3 := hh.2
    simp only [Set.mem_ofPred_eq]
    omega
  · have h3 := hh.2
    simp only [map_sub, map_nsmul, nsmul_eq_mul]
    nlinarith [mul_nonneg (Int.natCast_nonneg n) hg.le]

/-- **Expansions exist and depend only on the chamber**: for a level `φ₀` vanishing on no `gᵢ`
and a series `y` which is finite below for every level of the chamber of `φ₀`, some series `f`
with `∏ (gᵢ - 1) f = y` is finite below for all these levels. -/
theorem exists_seriesAction_prod_eq {ι : Type*} (s : Finset ι) (g : ι → G) {φ₀ : G →+ ℤ}
    (y : G → R) (hg : ∀ i ∈ s, φ₀ (g i) ≠ 0)
    (hy : ∀ φ : G →+ ℤ, (∀ i ∈ s, 0 < φ₀ (g i) * φ (g i)) → IsFiniteBelow φ y) :
    ∃ f : G → R, seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (g i) 1 - 1)) f = y ∧
      ∀ φ : G →+ ℤ, (∀ i ∈ s, 0 < φ₀ (g i) * φ (g i)) → IsFiniteBelow φ f := by
  classical
  suffices H : ∀ (t : Finset ι), t ⊆ s → ∃ f : G → R,
      seriesAction (∏ i ∈ t, (AddMonoidAlgebra.single (g i) 1 - 1)) f = y ∧
      ∀ φ : G →+ ℤ, (∀ i ∈ s, 0 < φ₀ (g i) * φ (g i)) → IsFiniteBelow φ f from H s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨y, by simp, hy⟩
  | insert i t hi ih =>
    intro hts
    obtain ⟨f, hf, hfin⟩ := ih fun j hj => hts (Finset.mem_insert_of_mem hj)
    have his : i ∈ s := hts (Finset.mem_insert_self i t)
    have hmem : ∀ j ∈ s, 0 < φ₀ (g j) * φ₀ (g j) := fun j hj => mul_self_pos.2 (hg j hj)
    rcases (hg i his).lt_or_gt with hlt | hgt
    · -- expand in the direction of `-gᵢ`
      set y' := seriesAction (-AddMonoidAlgebra.single (-g i) 1) f with hy'
      have hy'fin := fun φ hφ => (hfin φ hφ).seriesAction (-AddMonoidAlgebra.single (-g i) 1)
      refine ⟨geometricSolution (-g i) y', ?_, fun φ hφ => isFiniteBelow_geometricSolution
        (by rw [map_neg]; nlinarith [hφ i his]) (hy'fin φ hφ)⟩
      have hd : (AddMonoidAlgebra.single (g i) 1 - 1 : AddMonoidAlgebra R G) =
          -AddMonoidAlgebra.single (g i) 1 * (AddMonoidAlgebra.single (-g i) 1 - 1) := by
        rw [mul_sub, mul_one, neg_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
          one_mul, ← AddMonoidAlgebra.one_def]
        abel
      rw [Finset.prod_insert hi, mul_comm, map_mul, Module.End.mul_apply, hd, map_mul,
        Module.End.mul_apply, seriesAction_geometricSolution (φ := φ₀) (by rw [map_neg]; linarith)
          (hy'fin φ₀ hmem)]
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_assoc,
        neg_mul_neg,
        AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def,
        mul_one, hf]
    · refine ⟨geometricSolution (g i) f, ?_, fun φ hφ => isFiniteBelow_geometricSolution
        (by nlinarith [hφ i his]) (hfin φ hφ)⟩
      rw [Finset.prod_insert hi, mul_comm, map_mul, Module.End.mul_apply,
        seriesAction_geometricSolution hgt (hfin φ₀ hmem), hf]

end Existence

/-- The push-forward of the expansion of `x / ∏ (gᵢ - 1)` is the expansion of the image of the
fraction. -/
theorem seriesAction_mapDomain_mapSeries {ι : Type*} (s : Finset ι) {g : ι → G} {π : G →+ H}
    {ψ : H →+ ℤ} {f : G → R} {x : AddMonoidAlgebra R G} (hf : IsFiniteBelow (ψ.comp π) f)
    (h : seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (g i) 1 - 1)) f = ⇑x.coeff) :
    seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (π (g i)) 1 - 1)) (mapSeries π f) =
      ⇑(AddMonoidAlgebra.mapDomain π x).coeff := by
  rw [← mapSeries_coeff, ← h, mapSeries_seriesAction hf]
  congr 2
  simp [← AddMonoidAlgebra.mapDomainRingHom_apply, map_prod, map_sub,
    AddMonoidAlgebra.mapDomainRingHom]

end GroupRing
