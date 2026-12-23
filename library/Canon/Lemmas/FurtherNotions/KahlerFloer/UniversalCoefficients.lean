/-
Universal coefficients for the Floer cohomology of compact Lagrangian submanifolds.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.BaseChange

/-!
# Universal coefficients

If `a` is no zero divisor of the ring `R` and the square of the differential over `R` is zero, then
multiplication by `a`, the reduction of the coefficients to `S = R / a` and a connecting map form
an exact sequence of Floer cohomology groups.

## Main results

* `FurtherNotions.KahlerFloer.exists_exact_gradedCohomology`
* `FurtherNotions.KahlerFloer.exists_exact_cohomologyOver`
-/

open Set Function EmbeddedKahler HeegaardFloer

noncomputable section

namespace FurtherNotions.KahlerFloer

variable {R S V W : Type*} [CommRing R] [CommRing S] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module S W] {d : V →ₗ[R] V} {d' : W →ₗ[S] W} {C : ℤ → Submodule R V} {C' : ℤ → Submodule S W}

/-- The class of a cocycle. -/
def cocycleClass (d : V →ₗ[R] V) (C : ℤ → Submodule R V) (k : ℤ) :
    ↥(C k ⊓ LinearMap.ker d) →ₗ[R] gradedCohomology d C k :=
  Submodule.mkQ _

/-- Every cohomology class is that of a cocycle. -/
theorem cocycleClass_surjective (k : ℤ) : Surjective (cocycleClass d C k) :=
  Submodule.mkQ_surjective _

/-- The class of a cocycle is zero exactly when it is a boundary. -/
theorem cocycleClass_eq_zero_iff {k : ℤ} {z : ↥(C k ⊓ LinearMap.ker d)} :
    cocycleClass d C k z = 0 ↔ ∃ y ∈ C (k - 1), d y = z :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

/-- A map factors through a surjective one that kills less. -/
theorem exists_factor {P A B : Type*} [AddCommGroup P] [AddCommGroup A] [AddCommGroup B]
    {f : P →+ A} (hf : Surjective f) {g : P →+ B} (h : ∀ p, f p = 0 → g p = 0) :
    ∃ φ : A →+ B, ∀ p, φ (f p) = g p :=
  ⟨f.liftOfSurjective hf ⟨g, h⟩, f.liftOfRightInverse_comp_apply _ _ ⟨g, h⟩⟩

/-- **Universal coefficients.**  If `a` kills nothing in a complex, which `c` maps onto another one
with the multiples of `a` as kernel, then multiplication by `a`, the map that `c` induces and a
connecting map form an exact sequence. -/
theorem exists_exact_gradedCohomology {c : V →+ W} {a : R} (hd : ∀ v, d' (c v) = c (d v))
    (hc : ∀ v, c v = 0 ↔ ∃ w, a • w = v) (ha : ∀ v : V, a • v = 0 → v = 0)
    (hC : ∀ i, ∀ v ∈ C i, c v ∈ C' i) (hC' : ∀ i, ∀ w ∈ C' i, ∃ v ∈ C i, c v = w)
    (hCa : ∀ i v, a • v ∈ C i → v ∈ C i) (hdC : ∀ i, ∀ v ∈ C i, d v ∈ C (i + 1))
    (hdd : ∀ v, d (d v) = 0) (k : ℤ) :
    ∃ (ρ : gradedCohomology d C k →+ gradedCohomology d' C' k)
      (β : gradedCohomology d' C' k →+ gradedCohomology d C (k + 1)),
      Exact (fun x : gradedCohomology d C k => a • x) ρ ∧ Exact ρ β ∧
        Exact β fun x : gradedCohomology d C (k + 1) => a • x := by
  have hk : k + 1 - 1 = k := add_sub_cancel_right k 1
  have hk' : k - 1 + 1 = k := sub_add_cancel k 1
  have hca : ∀ v, c (a • v) = 0 := fun v => (hc _).2 ⟨v, rfl⟩
  have hreg : ∀ v w : V, a • v = a • w → v = w := fun v w h =>
    sub_eq_zero.1 (ha _ (by rw [smul_sub, h, sub_self]))
  -- elements that become a boundary
  have key : ∀ z ∈ C k, ∀ y' ∈ C' (k - 1), d' y' = c z → ∃ u ∈ C k, ∃ y ∈ C (k - 1),
      a • u = z - d y := fun z hz y' hy' h => by
    obtain ⟨y, hy, rfl⟩ := hC' _ y' hy'
    obtain ⟨u, hu⟩ := (hc (z - d y)).1 (by rw [map_sub, ← hd, h, sub_self])
    exact ⟨u, hCa _ _ (hu ▸ sub_mem hz (hk' ▸ hdC _ y hy)), y, hy, hu⟩
  -- reduction of cocycles
  let r : ↥(C k ⊓ LinearMap.ker d) →+ gradedCohomology d' C' k :=
    .mk' (fun z => cocycleClass d' C' k ⟨c z, hC k _ z.2.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hd, LinearMap.mem_ker.1 z.2.2, map_zero]⟩)
      fun z w => (congrArg _ (Subtype.ext (map_add c _ _))).trans (map_add _ _ _)
  -- elements with a multiple of `a` as image
  let P : Submodule R (V × V) := (C k).prod (C (k + 1)) ⊓
    LinearMap.eqLocus (d ∘ₗ LinearMap.fst R V V) (a • LinearMap.snd R V V)
  have hP : ∀ p : P, d p.1.1 = a • p.1.2 := fun p => p.2.2
  let f : P →+ gradedCohomology d' C' k :=
    .mk' (fun p => cocycleClass d' C' k ⟨c p.1.1, hC k _ p.2.1.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hd, hP, hca]⟩)
      fun z w => (congrArg _ (Subtype.ext (map_add c _ _))).trans (map_add _ _ _)
  have hPk : ∀ p : P, p.1.2 ∈ C (k + 1) ⊓ LinearMap.ker d := fun p =>
    ⟨p.2.1.2, ha _ (by rw [← map_smul, ← hP, hdd])⟩
  let g : P →+ gradedCohomology d C (k + 1) :=
    .mk' (fun p => cocycleClass d C (k + 1) ⟨p.1.2, hPk p⟩) fun p q =>
      map_add (cocycleClass d C (k + 1)) ⟨_, hPk p⟩ ⟨_, hPk q⟩
  have hf : Surjective f := fun x => by
    obtain ⟨z', rfl⟩ := cocycleClass_surjective k x
    obtain ⟨z, hz, hzz⟩ := hC' k _ z'.2.1
    obtain ⟨w, hw⟩ := (hc (d z)).1 (by rw [← hd, hzz]; exact z'.2.2)
    exact ⟨⟨(z, w), ⟨hz, hCa _ _ (hw ▸ hdC _ z hz)⟩, hw.symm⟩,
      congrArg (cocycleClass d' C' k) (Subtype.ext hzz)⟩
  obtain ⟨ρ, hρ⟩ := exists_factor (f := (cocycleClass d C k).toAddMonoidHom)
    (cocycleClass_surjective k) (g := r) fun z hz => by
      obtain ⟨y, hy, h⟩ := cocycleClass_eq_zero_iff.1 hz
      exact cocycleClass_eq_zero_iff.2 ⟨c y, hC _ y hy, (hd y).trans (congrArg c h)⟩
  obtain ⟨β, hβ⟩ := exists_factor hf (g := g) fun p hp => by
    obtain ⟨y', hy', h⟩ := cocycleClass_eq_zero_iff.1 hp
    obtain ⟨u, hu, y, -, h⟩ := key p.1.1 p.2.1.1 y' hy' h
    refine cocycleClass_eq_zero_iff.2 ⟨u, hk.symm ▸ hu, hreg _ _ ?_⟩
    rw [← map_smul, h, map_sub, hdd, sub_zero, hP]
  refine ⟨ρ, β, fun x => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := cocycleClass_surjective k x
    obtain ⟨y', hy', h⟩ := cocycleClass_eq_zero_iff.1 ((hρ z).symm.trans h)
    obtain ⟨u, hu, y, hy, h⟩ := key z z.2.1 y' hy' h
    have hdu : d u = 0 := ha _ (by
      rw [← map_smul, h, map_sub, hdd, LinearMap.mem_ker.1 z.2.2, sub_zero])
    refine ⟨cocycleClass d C k ⟨u, hu, hdu⟩, (map_smul _ _ _).symm.trans
      (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
        (cocycleClass_eq_zero_iff.2 ⟨-y, neg_mem hy, ?_⟩)))⟩
    show d (-y) = a • u - z
    rw [h, map_neg]
    abel
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := cocycleClass_surjective k x
    refine (congrArg ρ (map_smul (cocycleClass d C k) a z).symm).trans ((hρ (a • z)).trans ?_)
    exact cocycleClass_eq_zero_iff.2 ⟨0, zero_mem _, (map_zero d').trans (hca z).symm⟩
  · obtain ⟨p, rfl⟩ := hf x
    obtain ⟨y, hy, h⟩ := cocycleClass_eq_zero_iff.1 ((hβ p).symm.trans h)
    have hz : p.1.1 - a • y ∈ C k ⊓ LinearMap.ker d :=
      ⟨sub_mem p.2.1.1 (Submodule.smul_mem _ a (hk ▸ hy)), by
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, h, hP, sub_self]⟩
    exact ⟨cocycleClass d C k ⟨_, hz⟩, (hρ ⟨_, hz⟩).trans (congrArg (cocycleClass d' C' k)
      (Subtype.ext ((map_sub c _ _).trans (by rw [hca, sub_zero]))))⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := cocycleClass_surjective k x
    have h := hβ ⟨(z, 0), ⟨z.2.1, zero_mem _⟩, (LinearMap.mem_ker.1 z.2.2).trans (smul_zero a).symm⟩
    exact (congrArg β (hρ z)).trans (h.trans (map_zero (cocycleClass d C (k + 1))))
  · obtain ⟨w, rfl⟩ := cocycleClass_surjective (k + 1) x
    obtain ⟨z, hz, h⟩ := cocycleClass_eq_zero_iff.1
      ((map_smul (cocycleClass d C (k + 1)) a w).trans h)
    rw [hk] at hz
    exact ⟨_, hβ ⟨(z, w), ⟨hz, w.2.1⟩, h⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := hf x
    refine (congrArg (a • ·) (hβ p)).trans ((map_smul (cocycleClass d C (k + 1)) a _).symm.trans
      (cocycleClass_eq_zero_iff.2 ⟨p.1.1, by rw [hk]; exact p.2.1.1, hP p⟩))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin m]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} {D : FloerData Y η L₀ θ₀ L₁ θ₁}

/-- **Universal coefficients for Floer cohomology**, for `S = R / a`. -/
theorem exists_exact_cohomologyOver (o : CoherentOrientation {D.J} D.firstSet D.secondSet)
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {a : R} (ha : a ∈ nonZeroDivisors R)
    (hS : Surjective (algebraMap R S)) (hk : RingHom.ker (algebraMap R S) = Ideal.span {a})
    (hd : D.differentialOver R o ∘ₗ D.differentialOver R o = 0) (k : ℤ) :
    ∃ (ρ : D.cohomologyOver R o k →+ D.cohomologyOver S o k)
      (β : D.cohomologyOver S o k →+ D.cohomologyOver R o (k + 1)),
      Exact (fun x : D.cohomologyOver R o k => a • x) ρ ∧ Exact ρ β ∧
        Exact β fun x : D.cohomologyOver R o (k + 1) => a • x := by
  have := finite_generator D
  have ha' : ∀ r, a * r = 0 → r = 0 := (mem_nonZeroDivisors_iff.1 ha).1
  refine exists_exact_gradedCohomology
    (c := (Finsupp.mapRange.linearMap (Algebra.linearMap R S)).toAddMonoidHom)
    (differentialOver_mapRange o R S) (fun v => ?_) (fun v hv => ?_) (fun i v hv => ?_)
    (fun i w hw => ?_) (fun i v hv => ?_) (fun i v hv => ?_) (fun v => LinearMap.congr_fun hd v) k
  · refine ⟨fun h => ?_, ?_⟩
    · have h1 : ∀ x, ∃ r, r * a = v x := fun x => by
        rw [← Ideal.mem_span_singleton', ← hk]
        exact DFunLike.congr_fun h x
      choose r hr using h1
      exact ⟨Finsupp.equivFunOnFinite.symm r, Finsupp.ext fun x => (mul_comm _ _).trans (hr x)⟩
    · rintro ⟨w, rfl⟩
      have h : algebraMap R S a = 0 := by
        rw [← RingHom.mem_ker, hk]
        exact Ideal.mem_span_singleton_self a
      exact Finsupp.ext fun x => (map_mul (algebraMap R S) a (w x)).trans (by rw [h, zero_mul]; rfl)
  · exact Finsupp.ext fun x => ha' _ (DFunLike.congr_fun hv x)
  · rw [Finsupp.mem_supported'] at hv ⊢
    exact fun x hx => (congrArg (algebraMap R S) (hv x hx)).trans (map_zero _)
  · classical
    refine ⟨Finsupp.equivFunOnFinite.symm fun x => if w x = 0 then 0 else surjInv hS (w x),
      (Finsupp.mem_supported' _ _).2 fun x hx => if_pos ((Finsupp.mem_supported' _ _).1 hw x hx),
      Finsupp.ext fun x => ?_⟩
    by_cases h : w x = 0 <;> simp [h, surjInv_eq]
  · rw [Finsupp.mem_supported'] at hv ⊢
    exact fun x hx => ha' _ (hv x hx)
  · exact map_differentialOver_le o R i (Submodule.mem_map_of_mem hv)

end FurtherNotions.KahlerFloer
