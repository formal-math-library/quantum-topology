/-
A triangular complex whose blocks have the cohomology of the states of a diagram.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.GradedInjection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.WeightedCube

/-!
# Complexes with blocks for the states of a diagram

Let the generators of a complex over a field of characteristic zero be sorted by the states of a
diagram, let the differential and the dots go from a state to larger states only, and let every
block have the cohomology of its state: a basis of labellings on which the dots act as markings.
Let there be a second such complex and two maps from the first to it: `φ`, an isomorphism on the
cohomology of the blocks, and the weight `b`, whose commutator with the dots is a multiple of the
dots, on the cohomology of the blocks. Then the complex has Khovanov homology.

## Main definitions

* `SymplecticKhovanov.stateGrade`: the state and the remaining degree of an enhanced state.

## Main results

* `SymplecticKhovanov.nonempty_gradedCohomology_equiv_of_homotopy`: homotopy equivalent complexes.
* `SymplecticKhovanov.nonempty_gradedCohomology_equiv_of_blocks`: the complex has Khovanov homology.
-/

open scoped DirectSum
open EmbeddedKahler KhovanovB Function FurtherProofs.SymplecticKhovanov

namespace SymplecticKhovanov

/-- Graded complexes of vector spaces that are homotopy equivalent have isomorphic cohomology. -/
theorem nonempty_gradedCohomology_equiv_of_homotopy {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {d h : Module.End K V} {D : Module.End K W}
    {C : ℤ → Submodule K V} {C' : ℤ → Submodule K W} {q : V →ₗ[K] W} {j : W →ₗ[K] V}
    (hj : ∀ c, d (j c) = j (D c)) (hq : ∀ v, q (d v) = D (q v)) (hqj : ∀ c, q (j c) = c)
    (hjq : ∀ v, j (q v) = v - d (h v) - h (d v)) (hjC : ∀ k, ∀ c ∈ C' k, j c ∈ C k)
    (hqC : ∀ k, ∀ v ∈ C k, q v ∈ C' k) (hhC : ∀ k, ∀ v ∈ C (k + 1), h v ∈ C k) (k : ℤ) :
    Nonempty (gradedCohomology d C k ≃ₗ[K] gradedCohomology D C' k) := by
  obtain ⟨f, hf⟩ := SeidelSmith.exists_injective_gradedCohomology (D := d) (D' := D) (C := C)
    (C' := C') (P := -j) (Q := q) (K := h) (LinearMap.ext fun c => by simp [hj])
    (LinearMap.ext fun v => (hq v).symm) (LinearMap.ext fun v => by simp [hjq]; abel)
    (fun k => by rintro _ ⟨c, hc, rfl⟩; exact neg_mem (hjC k c hc))
    (fun k => by rintro _ ⟨v, hv, rfl⟩; exact hqC k v hv)
    (fun k => by rintro _ ⟨v, hv, rfl⟩; exact hhC k v hv) k
  obtain ⟨g, hg⟩ := SeidelSmith.exists_injective_gradedCohomology (D := D) (D' := d) (C := C')
    (C' := C) (P := -q) (Q := j) (K := 0) (LinearMap.ext fun c => by simp [hq])
    (LinearMap.ext fun c => hj c) (LinearMap.ext fun c => by simp [hqj])
    (fun k => by rintro _ ⟨v, hv, rfl⟩; exact neg_mem (hqC k v hv))
    (fun k => by rintro _ ⟨c, hc, rfl⟩; exact hjC k c hc)
    (fun k => by rintro _ ⟨v, hv, rfl⟩; exact zero_mem _) k
  exact SeidelSmith.nonempty_linearEquiv_of_injective hf hg

/-- The state of an enhanced state and the difference of its two degrees. -/
def stateGrade {P : Diagram.PD} (o : P.Orientation) (x : EnhancedState P) : P.State × ℤ :=
  (x.state, x.homologicalDegree o - x.quantumDegree o)

section Blocks

variable {K ι κ : Type*} [Field K] {P : Diagram.PD} {o : P.Orientation}
  [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ] {σ : ι → P.State × ℤ}
  {σ' : κ → P.State × ℤ} {d d₀ : Module.End K (ι → K)} {d' d₀' : Module.End K (κ → K)}
  {φ φ₀ b b₀ : (ι → K) →ₗ[K] (κ → K)} {X X₀ : P.Edge → Module.End K (ι → K)}
  {X₀' : P.Edge → Module.End K (κ → K)} {w : K} {ζ : (EnhancedState P → K) →ₗ[K] (ι → K)}

/-- **Complexes whose blocks have the cohomology of the states have Khovanov homology.** -/
theorem nonempty_gradedCohomology_equiv_of_blocks [CharZero K] (hd : IsBlockMap σ σ 1 d d₀)
    (hdd : ∀ v, d (d v) = 0) (hd' : IsBlockMap σ' σ' 1 d' d₀') (hdd' : ∀ v, d' (d' v) = 0)
    (hζ : IsCohomologyBasis σ (stateGrade o) d₀ ζ) (hφ : IsBlockMap σ σ' 0 φ φ₀)
    (hφd : ∀ v, φ (d v) = d' (φ v)) (hφζ : IsCohomologyBasis σ' (stateGrade o) d₀' (φ₀ ∘ₗ ζ))
    (hb : IsBlockMap σ σ' 0 b b₀) (hbd : ∀ v, b (d v) = d' (b v))
    (hX : ∀ e, IsBlockMap σ σ 2 (X e) (X₀ e)) (hXd : ∀ e v, X e (d v) = d (X e v))
    (hX' : ∀ e v, X₀' e (d₀' v) = d₀' (X₀' e v))
    (hmark : ∀ e s, ∀ ℓ : P.Circle s → Bool, ∃ u, X₀ e (ζ (Pi.single ⟨s, ℓ⟩ 1)) =
      (if ℓ (P.circleOf s e) = false then
        ζ (Pi.single ⟨s, update ℓ (P.circleOf s e) true⟩ 1) else 0) + d₀ u)
    (hφX : ∀ e x, ∃ u, φ₀ (X₀ e (ζ (Pi.single x 1))) - X₀' e (φ₀ (ζ (Pi.single x 1))) = d₀' u)
    (hw : w ≠ 0) (hbX : ∀ e x, ∃ u, b₀ (X₀ e (ζ (Pi.single x 1))) - X₀' e (b₀ (ζ (Pi.single x 1))) =
      w • φ₀ (X₀ e (ζ (Pi.single x 1))) + d₀' u)
    (hne : ∀ s k, s k = false → ∃ ℓ, ∀ u, ∃ y, (σ y).1 = update s k true ∧
      d (ζ (Pi.single ⟨s, ℓ⟩ 1)) y ≠ d₀ u y)
    {C : ℤ → Submodule K (ι → K)} (hC : ∀ k f, f ∈ C k ↔ ∀ x, f x ≠ 0 → (σ x).2 = k) (k : ℤ) :
    Nonempty (gradedCohomology d C k ≃ₗ[K] ⨁ i : ℤ, homology K P o i (i - k)) := by
  obtain ⟨p, q, j, h, D, hq, hj, hh, hpi, hpd, hD, hdj, hqj, hqd, hjq⟩ :=
    exists_minimalModel hd hdd hζ
  obtain ⟨p', q', j', h', D', hq', hj', -, hpi', hpd', -, hdj', hqj', hqd', -⟩ :=
    exists_minimalModel hd' hdd' hφζ
  -- the comparison is invertible on the minimal models
  have hΦ : IsBlockMap (stateGrade o) (stateGrade o) 0 (q' ∘ₗ φ ∘ₗ j) LinearMap.id := by
    have h := (hj.comp hφ).comp hq'
    rwa [show p' ∘ₗ φ₀ ∘ₗ ζ = LinearMap.id from LinearMap.ext hpi'] at h
  obtain ⟨V, hV, hV₁, hV₂⟩ := hΦ.exists_inverse
  have hVD : ∀ c, V (D' c) = D (V c) := fun c => by
    have h1 : D' (q' (φ (j (V c)))) = q' (φ (j (D (V c)))) := by rw [← hqd', ← hφd, hdj]
    have h2 : q' (φ (j (V c))) = c := hV₁ c
    rw [h2] at h1
    rw [h1]
    exact hV₂ _
  have hb₁ := ((hj.comp hb).comp hq').comp hV
  have hX₁ := fun e => (hj.comp (hX e)).comp hq
  -- the maps inside the blocks
  have hb₀ : ∀ v, b₀ (d₀ v) = d₀' (b₀ v) := LinearMap.congr_fun ((hd.comp hb).unique (by
    have h := hb.comp hd'
    rwa [show d' ∘ₗ b = b ∘ₗ d from LinearMap.ext fun v => (hbd v).symm] at h))
  have hφ₀ : ∀ v, φ₀ (d₀ v) = d₀' (φ₀ v) := LinearMap.congr_fun ((hd.comp hφ).unique (by
    have h := hφ.comp hd'
    rwa [show d' ∘ₗ φ = φ ∘ₗ d from LinearMap.ext fun v => (hφd v).symm] at h))
  have hX₀ : ∀ e v, X₀ e (d₀ v) = d₀ (X₀ e v) := fun e => LinearMap.congr_fun
    ((hd.comp (hX e)).unique (by
      have h := (hX e).comp hd
      rwa [show d ∘ₗ X e = X e ∘ₗ d from LinearMap.ext fun v => (hXd e v).symm] at h))
  have hζp : ∀ {v}, d₀ v = 0 → ∃ u, ζ (p v) = v - d₀ u := fun {v} hv => by
    obtain ⟨c, u, rfl⟩ := hζ.exists_eq v hv
    exact ⟨u, by rw [map_add, hpi, hpd, add_zero, add_sub_cancel_right]⟩
  have hζp' : ∀ {v}, d₀' v = 0 → ∃ u, φ₀ (ζ (p' v)) = v - d₀' u := fun {v} hv => by
    obtain ⟨c, u, rfl⟩ := hφζ.exists_eq v hv
    exact ⟨u, by rw [map_add, hpi', hpd', add_zero, add_sub_cancel_right]; rfl⟩
  have hpφ : ∀ {v}, d₀ v = 0 → p' (φ₀ v) = p v := fun {v} hv => by
    obtain ⟨u, hu⟩ := hζp hv
    have h1 : p' (φ₀ (ζ (p v))) = p v := hpi' (p v)
    rw [← h1, hu, map_sub, map_sub, hφ₀, hpd', sub_zero]
  have hXζ : ∀ e c, d₀ (X₀ e (ζ c)) = 0 := fun e c => by rw [← hX₀, hζ.map_eq_zero, map_zero]
  have hpX : ∀ e c, p (X₀ e (ζ c)) = p' (X₀' e (φ₀ (ζ c))) := fun e => LinearMap.congr_fun
    (f := p ∘ₗ X₀ e ∘ₗ ζ) (g := p' ∘ₗ X₀' e ∘ₗ φ₀ ∘ₗ ζ) (LinearMap.pi_ext' fun x =>
      LinearMap.ext_ring (by
        obtain ⟨u, hu⟩ := hφX e x
        change p (X₀ e (ζ (Pi.single x 1))) = p' (X₀' e (φ₀ (ζ (Pi.single x 1))))
        rw [← hpφ (hXζ e _), eq_add_of_sub_eq hu, map_add, hpd', zero_add]))
  have hmark' : ∀ e s, ∀ ℓ ℓ' : P.Circle s → Bool, (q ∘ₗ X e ∘ₗ j) (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
      if ℓ (P.circleOf s e) = false ∧ ℓ' = update ℓ (P.circleOf s e) true then 1 else 0 := by
    intro e s ℓ ℓ'
    obtain ⟨u, hu⟩ := hmark e s ℓ
    refine ((hX₁ e).apply_eq (x := ⟨s, ℓ⟩) (y := ⟨s, ℓ'⟩) rfl).trans ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu, map_add, hpd, add_zero]
    by_cases h0 : ℓ (P.circleOf s e) = false
    · rw [if_pos h0, hpi, Pi.single_apply]
      simp only [h0, true_and, EnhancedState.mk.injEq, heq_eq_eq]
    · rw [if_neg h0, if_neg fun h => h0 h.1, map_zero, Pi.zero_apply]
  have hcomm : ∀ e s, ∀ ℓ ℓ' : P.Circle s → Bool, ((V ∘ₗ q' ∘ₗ b ∘ₗ j) ∘ₗ (q ∘ₗ X e ∘ₗ j) -
      (q ∘ₗ X e ∘ₗ j) ∘ₗ (V ∘ₗ q' ∘ₗ b ∘ₗ j)) (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
        w * (q ∘ₗ X e ∘ₗ j) (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ := by
    intro e s ℓ ℓ'
    refine ((((hX₁ e).comp hb₁).sub (hb₁.comp (hX₁ e))).apply_eq (x := ⟨s, ℓ⟩) (y := ⟨s, ℓ'⟩)
      rfl).trans ?_
    rw [(hX₁ e).apply_eq (x := ⟨s, ℓ⟩) (y := ⟨s, ℓ'⟩) rfl]
    obtain ⟨u, hu⟩ := hbX e ⟨s, ℓ⟩
    obtain ⟨u₁, hu₁⟩ := hζp (hXζ e (Pi.single ⟨s, ℓ⟩ 1))
    obtain ⟨u₂, hu₂⟩ := hζp' (v := b₀ (ζ (Pi.single ⟨s, ℓ⟩ 1))) (by
      rw [← hb₀, hζ.map_eq_zero, map_zero])
    change (p' (b₀ (ζ (p (X₀ e (ζ (Pi.single ⟨s, ℓ⟩ 1)))))) -
      p (X₀ e (ζ (p' (b₀ (ζ (Pi.single ⟨s, ℓ⟩ 1))))))) ⟨s, ℓ'⟩ =
        w * p (X₀ e (ζ (Pi.single ⟨s, ℓ⟩ 1))) ⟨s, ℓ'⟩
    rw [hpX e (p' _), hu₁, hu₂, map_sub, map_sub, map_sub, map_sub, hb₀, hX', hpd', hpd', sub_zero,
      sub_zero, ← map_sub, hu, map_add, hpd', add_zero, map_smul, hpφ (hXζ e _)]
    rfl
  -- the gradings
  let C' (k : ℤ) : Submodule K (EnhancedState P → K) :=
    ⨅ x ∈ {x : EnhancedState P | (stateGrade o x).2 ≠ k}, LinearMap.ker (LinearMap.proj x)
  have hC' : ∀ k f, f ∈ C' k ↔ ∀ x, f x ≠ 0 → (stateGrade o x).2 = k := fun k f => by
    simp only [C', Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
    exact forall_congr' fun x => not_imp_comm
  have h₃ := nonempty_gradedCohomology_equiv_of_homotopy (C := C) (C' := C') hdj hqd hqj hjq
    (fun k c hc => (hC k _).2 fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hj.hasEntries.exists_ne_zero hy
      rw [hxy.2, (hC' k c).1 hc x hx, add_zero])
    (fun k v hv => (hC' k _).2 fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hq.hasEntries.exists_ne_zero hy
      rw [hxy.2, (hC k v).1 hv x hx, add_zero])
    (fun k v hv => (hC k _).2 fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hh.exists_ne_zero hy
      rw [hxy, (hC _ v).1 hv x hx, add_sub_cancel_right]) k
  have hDσ : ∀ x y, D (Pi.single x 1) y ≠ 0 →
      x.state < y.state ∧ (stateGrade o y).2 = (stateGrade o x).2 + 1 := fun x y hxy => by
    rw [hD] at hxy
    obtain ⟨z, hz, hzy⟩ := hq.diagonal.exists_ne_zero hxy
    obtain ⟨z', hz', hzz⟩ := hd.strict.exists_ne_zero hz
    have h1 := hj.hasEntries x z' hz'
    exact ⟨(h1.1.trans_lt hzz.1).trans_eq hzy.1, by rw [hzy.2, hzz.2, h1.2, add_zero, add_zero]⟩
  have hDD : D * D = 0 := LinearMap.ext fun c => by
    change D (D c) = 0
    rw [← hqj c, ← hqd, ← hqd, hdd, map_zero]
  have hbD : Commute (V ∘ₗ q' ∘ₗ b ∘ₗ j) D := LinearMap.ext fun c => by
    change V (q' (b (j (D c)))) = D (V (q' (b (j c))))
    rw [← hdj, hbd, hqd', hVD]
  have hXD : ∀ e, Commute (q ∘ₗ X e ∘ₗ j) D := fun e => LinearMap.ext fun c => by
    change q (X e (j (D c))) = D (q (X e (j c)))
    rw [← hdj, hXd, hqd]
  have hedge : ∀ s k, s k = false → ∃ ℓ ℓ', D (Pi.single ⟨s, ℓ⟩ 1) ⟨update s k true, ℓ'⟩ ≠ 0 := by
    intro s k hs
    obtain ⟨ℓ, hℓ⟩ := hne s k hs
    refine ⟨ℓ, ?_⟩
    by_contra! h0
    let a : ι → K := {y | (σ y).1 = update s k true}.indicator (d (ζ (Pi.single ⟨s, ℓ⟩ 1)))
    have hdζ : ∀ c, d (ζ c) = (d - d₀) (ζ c) := fun c => by
      rw [LinearMap.sub_apply, hζ.map_eq_zero, sub_zero]
    have hpa : p a = 0 := by
      rw [map_indicator (f := p) (B := {x | x.state = update s k true}) fun x y h => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, (hq.diagonal x y h).1]; rfl]
      refine Set.indicator_eq_zero.2 (Set.disjoint_left.2 fun x hx hx' => hx ?_)
      obtain ⟨t, ℓ'⟩ := x
      obtain rfl : t = update s k true := hx'
      refine Eq.trans ?_ (h0 ℓ')
      rw [hD, hdζ, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub, ← map_sub, ← neg_sub (j _), map_neg,
        map_neg, Pi.neg_apply, neg_eq_zero]
      by_contra h5
      obtain ⟨z, hz, hzt⟩ := hq.diagonal.exists_ne_zero h5
      obtain ⟨z', hz', hzz⟩ := hd.strict.exists_ne_zero hz
      exact not_lt_of_lt_update hs (hj.strict _ z' hz').1 (hzz.1.trans_eq hzt.1)
    have hda : d₀ a = 0 := by
      rw [map_indicator (f := d₀) (B := {y | (σ y).1 = update s k true}) fun x y h => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, (hd.diagonal x y h).1]]
      refine Set.indicator_eq_zero.2 (Set.disjoint_left.2 fun y hy hy' => hy ?_)
      by_contra h5
      obtain ⟨z, hz, hzy⟩ := hd.strict.exists_ne_zero (v := d (ζ (Pi.single ⟨s, ℓ⟩ 1))) (y := y) (by
        rw [LinearMap.sub_apply, hdd, zero_sub, Pi.neg_apply]
        exact neg_ne_zero.2 h5)
      rw [hdζ] at hz
      obtain ⟨z', hz', hzz⟩ := hd.strict.exists_ne_zero hz
      exact not_lt_of_lt_update hs ((congrArg Prod.fst (hζ.hasEntries _ z' hz')).trans_lt hzz.1)
        (hzy.1.trans_eq hy')
    obtain ⟨u, hu⟩ := hζp hda
    obtain ⟨y, hy, hyu⟩ := hℓ u
    refine hyu ?_
    rw [hpa, map_zero, eq_comm, sub_eq_zero] at hu
    rw [← hu]
    exact (Set.indicator_of_mem (s := {y | (σ y).1 = update s k true}) hy _).symm
  have h₄ := nonempty_gradedCohomology_equiv_directSum_homology_of_weight o
    (fun x => (stateGrade o x).2) (d := D) (b := V ∘ₗ q' ∘ₗ b ∘ₗ j) (X := fun e => q ∘ₗ X e ∘ₗ j) hw
    (fun _ => rfl) hDσ (fun x y h => (hb₁.hasEntries x y h).imp_right fun h => by simpa using h)
    (fun e x y h => ((hX₁ e).hasEntries x y h).1) hmark' hcomm hDD hbD hXD hedge hC' k
  exact ⟨h₃.some.trans h₄.some⟩

end Blocks

end SymplecticKhovanov
