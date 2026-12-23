/-
Finitely generated kernels of characters of finite-index subgroups.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.CharacterKernel
import Canon.Lemmas.GroupTheory.VirtualFibring.RowFiltration

/-!
# Finitely generated kernels on subgroups of finite index

Let `Γ` be finitely generated with vanishing first cohomology in the modules over the division
ring `D`.  There is a finite set of coefficients, found before any subgroup is chosen, such that a
surjective character of a normal subgroup of finite index has finitely generated kernel as soon as
these coefficients are approximable at the character and at its inverse.

The chains of the Cayley graph of `Γ` are pushed up with approximants that depend on the coset of
the vertex, and the paths so found are read in the generators of Schreier.

* `VirtualFibring.exists_eqvGen_of_push`: pushing with data that depend on the vertex.
* `VirtualFibring.exists_finset_fg_ker`: the criterion.
-/

open MonoidAlgebra

namespace VirtualFibring

universe u

section Push

variable {H : Type*} [Group H] {κ : Type} [Fintype κ] (s : κ → H)

/-- If one-chains can be pushed upwards by data depending on the vertex, two vertices of
non-negative height are joined by edges that start at bounded height. -/
theorem exists_eqvGen_of_push (hs : Subgroup.closure (Set.range s) = ⊤) (φ : H → ℤ) (L : ℤ)
    (W : H → κ → MonoidAlgebra ℚ H) (X : κ → H → κ → MonoidAlgebra ℚ H)
    (hW : ∀ x k, ∀ y ∈ (W x k).coeff.support, φ x + L ≤ φ y)
    (hX : ∀ i x, boundary s (X i x) =
      boundary s (W (x * s i)) - boundary s (W x) - (of ℚ H (x * s i) - of ℚ H x))
    (hX' : ∀ i x k, ∀ y ∈ (X i x k).coeff.support, φ x + 1 ≤ φ y)
    {g h : H} (hg : 0 ≤ φ g) (hh : 0 ≤ φ h) :
    Relation.EqvGen (fun x y => ∃ i, L ≤ φ x ∧ y = x * s i) g h := by
  classical
  let lin : (H → κ → MonoidAlgebra ℚ H) → MonoidAlgebra ℚ H →ₗ[ℚ] (κ → MonoidAlgebra ℚ H) :=
    fun f => (Finsupp.linearCombination ℚ f).comp (coeffLinearEquiv ℚ).toLinearMap
  have hlin : ∀ f x q, lin f (single x q) = q • f x := fun f x q => by
    simp [lin, coeffLinearEquiv]
  -- supports of linear extensions
  have hsupp : ∀ (f : H → κ → MonoidAlgebra ℚ H) a k r,
      (∀ x ∈ a.coeff.support, ∀ y ∈ (f x k).coeff.support, r ≤ φ y) →
      ∀ y ∈ (lin f a k).coeff.support, r ≤ φ y := fun f a k r hf y hy => by
    have e : lin f a k = ∑ x ∈ a.coeff.support, a.coeff x • f x k := by
      conv_lhs => rw [← sum_coeff_single a]
      simp [Finsupp.sum, hlin, Finset.sum_apply]
    rw [e, coeff_sum] at hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
    rw [coeff_smul] at hxy
    exact hf x hx y (Finsupp.support_smul hxy)
  let c := of ℚ H h - of ℚ H g
  have hc : ∀ x ∈ c.coeff.support, 0 ≤ φ x := fun x hx => by
    simp only [c, coeff_sub, of_apply, coeff_single] at hx
    rcases Finset.mem_union.1 (Finsupp.support_sub hx) with hx | hx <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)] <;> assumption
  have hbd : ∀ i a, boundary s (lin (X i) a) =
      boundary s (lin W (a * of ℚ H (s i))) - boundary s (lin W a) -
        (a * of ℚ H (s i) - a) := by
    intro i a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' =>
      simp only [map_add, add_mul, ha, ha']
      abel
    | single x q =>
      simp only [of_apply, single_mul_single, mul_one, hlin, LinearMap.map_smul_of_tower, hX,
        smul_sub, smul_single', mul_one]
  let T : (κ → MonoidAlgebra ℚ H) → κ → MonoidAlgebra ℚ H :=
    fun P => lin W c - ∑ i, lin (X i) (P i)
  have hT : ∀ P, boundary s P = c → boundary s (T P) = c := by
    intro P hP
    have hc' : ∑ i, (P i * of ℚ H (s i) - P i) = c := by
      rw [← hP]
      simp [boundary, mul_sub]
    simp only [T, map_sub, map_sum, hbd, Finset.sum_sub_distrib] at hc' ⊢
    rw [← hc']
    simp only [map_sub, map_sum]
    abel
  obtain ⟨p, hp⟩ := exists_boundary_eq s hs (g⁻¹ * h)
  let P := of ℚ H g • p
  have hP : boundary s P = c := by
    rw [map_smul, hp, smul_eq_mul, mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]
  obtain ⟨r, hr⟩ :=
    ((Finset.univ.biUnion fun k => (P k).coeff.support).image φ).bddBelow
  have hiter : ∀ n : ℕ, boundary s (T^[n] P) = c ∧
      ∀ k, ∀ y ∈ (T^[n] P k).coeff.support, min L (r + n) ≤ φ y := by
    intro n
    induction n with
    | zero =>
      refine ⟨hP, fun k y hy => (min_le_right _ _).trans ?_⟩
      simpa using hr (Finset.mem_image_of_mem φ
        (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hy⟩))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hT _ ih.1, fun k y hy => ?_⟩
      simp only [T, Pi.sub_apply, Finset.sum_apply, coeff_sub, coeff_sum] at hy
      rcases Finset.mem_union.1 (Finsupp.support_sub hy) with hy | hy
      · refine (min_le_left _ _).trans (hsupp W c k L (fun x hx z hz => ?_) y hy)
        linarith [hW x k z hz, hc x hx]
      · obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
        refine hsupp (X i) _ k _ (fun x hx z hz => ?_) y hy
        have h1 := ih.2 i x hx
        have h2 := hX' i x k z hz
        omega
  obtain ⟨hQc, hQ⟩ := hiter (L - r).toNat
  generalize T^[(L - r).toNat] P = Q at hQc hQ
  -- evaluate on the indicator function of the component of `g`
  let E := Relation.EqvGen fun x y => ∃ i, L ≤ φ x ∧ y = x * s i
  let f : H → ℚ := fun y => if E g y then 1 else 0
  let ev : MonoidAlgebra ℚ H →+ ℚ :=
    (Finsupp.liftAddHom fun y => AddMonoidHom.mulRight (f y)).comp coeffAddEquiv.toAddMonoidHom
  have hev : ∀ y q, ev (single y q) = q * f y := fun y q => by simp [ev]
  have hev0 : ev c = 0 := by
    rw [← hQc]
    show ev (∑ i, Q i * (of ℚ H (s i) - 1)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← sum_coeff_single (Q i), Finsupp.sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [mul_sub, mul_one, of_apply, single_mul_single, mul_one, map_sub, hev, hev, sub_eq_zero]
    have hyL : L ≤ φ y := le_trans (le_min le_rfl (by omega)) (hQ i y hy)
    have hedge : E y (y * s i) := .rel _ _ ⟨i, hyL, rfl⟩
    congr 1
    exact if_congr ⟨fun e => .trans _ _ _ e (.symm _ _ hedge), fun e => .trans _ _ _ e hedge⟩
      rfl rfl
  by_contra hne
  simp only [c, map_sub, of_apply, hev, f, E, if_neg hne,
    if_pos (Relation.EqvGen.refl g)] at hev0
  norm_num at hev0

variable {D : Type u} [Ring D] (J : MonoidAlgebra ℚ H →+* D)

/-- The pushing data come from an identity for every edge and from approximation of the finitely
many coefficients in each coset. -/
theorem exists_eqvGen_of_identity (hs : Subgroup.closure (Set.range s) = ⊤) (S : Set D)
    (w : κ → D) (hwS : ∀ k, w k ∈ S)
    (hid : ∀ i, ∃ (m : ℕ) (b : Fin m → D) (z : Fin m → κ → MonoidAlgebra ℚ H)
      (e : κ → MonoidAlgebra ℚ H), boundary s e = of ℚ H (s i) - 1 ∧
        (∀ j, boundary s (z j) = 0) ∧ (∀ j, b j ∈ S) ∧
        J ∘ e = J (of ℚ H (s i)) • w - w + ∑ j, b j • (J ∘ z j))
    (ρ : H → H) (hρ : (Set.range ρ).Finite) (φ : H → ℤ)
    (hinc : ∀ i, ∃ C, ∀ x, φ x + C ≤ φ (x * s i))
    (F : ℤ → AddSubgroup D) (hmono : ∀ r r', r' ≤ r → F r ≤ F r')
    (hone : ∃ r, (1 : D) ∈ F r)
    (hshift : ∀ x r, ∀ y ∈ F r, J (of ℚ H (x * (ρ x)⁻¹)) * y ∈ F (r + φ x))
    (hright : ∀ a, ∃ C, ∀ r, ∀ y ∈ F r, y * J a ∈ F (r + C))
    (hsupp : ∀ r a, J a ∈ F r → ∀ y ∈ a.coeff.support, r ≤ φ y)
    (happ : ∀ d ∈ S, ∀ t ∈ Set.range ρ, ∀ r, ∃ a, J (of ℚ H t) * d - J a ∈ F r) :
    ∃ L, ∀ g h, 0 ≤ φ g → 0 ≤ φ h →
      Relation.EqvGen (fun x y => ∃ i, L ≤ φ x ∧ y = x * s i) g h := by
  classical
  choose m b z e he hz hbS hid using hid
  choose C hC using hinc
  choose C' hC' using fun (p : (i : κ) × Fin (m i) × κ) => hright (z p.1 p.2.1 p.2.2)
  obtain ⟨M₁, hM₁⟩ := Finite.bddAbove_range fun i => 1 - C i
  obtain ⟨M₂, hM₂⟩ := Finite.bddAbove_range fun p => 1 - C' p
  let M : ℤ := max 1 (max M₁ M₂)
  choose! A hA using fun d (hd : d ∈ S) t (ht : t ∈ Set.range ρ) => happ d hd t ht M
  have hπ : ∀ x, of ℚ H (x * (ρ x)⁻¹) * of ℚ H (ρ x) = of ℚ H x := fun x => by
    rw [← map_mul, inv_mul_cancel_right]
  -- the error of moving an approximant to a vertex
  have hΔ : ∀ d ∈ S, ∀ x,
      J (of ℚ H x) * d - J (of ℚ H (x * (ρ x)⁻¹) * A d (ρ x)) ∈ F (M + φ x) := fun d hd x => by
    have := hshift x M _ (hA d hd (ρ x) ⟨x, rfl⟩)
    rwa [mul_sub, ← mul_assoc, ← map_mul J, hπ, ← map_mul J] at this
  -- lower bounds of the approximants
  obtain ⟨r₀, hr₀⟩ := hone
  choose C'' hC'' using fun (p : κ × hρ.toFinset) => hright (A (w p.1) p.2)
  obtain ⟨L, hL⟩ := Finite.bddBelow_range fun p => r₀ + C'' p
  let W : H → κ → MonoidAlgebra ℚ H :=
    fun x k => of ℚ H (x * (ρ x)⁻¹) * A (w k) (ρ x)
  let X : κ → H → κ → MonoidAlgebra ℚ H := fun i x => W (x * s i) - W x
    + ∑ j, (of ℚ H (x * (ρ x)⁻¹) * A (b i j) (ρ x)) • z i j - of ℚ H x • e i
  refine ⟨L, fun g h hg hh => exists_eqvGen_of_push s hs φ L W X (fun x k => ?_)
    (fun i x => ?_) (fun i x k => ?_) hg hh⟩
  · refine hsupp _ _ ?_
    have h1 := hC'' (k, ⟨ρ x, hρ.mem_toFinset.2 ⟨x, rfl⟩⟩) r₀ 1 hr₀
    rw [one_mul] at h1
    have h2 := hshift x _ _ (hmono _ L (hL ⟨_, rfl⟩) h1)
    rw [add_comm L (φ x), ← map_mul] at h2
    exact h2
  · simp only [X, map_sub, map_add, map_smul, map_sum, hz, he, smul_eq_mul, mul_zero, Finset.sum_const_zero,
      add_zero, mul_sub, mul_one, map_mul]
  · refine hsupp _ _ ?_
    have hk := congrFun (hid i) k
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply] at hk
    have key : J (X i x k) =
        -(J (of ℚ H (x * s i)) * w k - J (W (x * s i) k))
          + (J (of ℚ H x) * w k - J (W x k))
          - ∑ j, (J (of ℚ H x) * b i j - J (of ℚ H (x * (ρ x)⁻¹) * A (b i j) (ρ x))) *
              J (z i j k) := by
      simp only [X, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        map_sub, map_add, map_sum, map_mul, hk, sub_mul, mul_assoc, Finset.sum_sub_distrib,
        mul_add, mul_sub, Finset.mul_sum]
      abel
    rw [key]
    have hM : 1 ≤ M ∧ 1 ≤ M + C i := by
      have := hM₁ ⟨i, rfl⟩
      have := le_max_left 1 (max M₁ M₂)
      have := le_max_left M₁ M₂
      have := le_max_right 1 (max M₁ M₂)
      constructor <;> linarith
    refine sub_mem (add_mem (neg_mem (hmono _ _ ?_ (hΔ _ (hwS k) _)))
      (hmono _ _ ?_ (hΔ _ (hwS k) _))) (sum_mem fun j _ => ?_)
    · linarith [hC i x]
    · linarith
    · refine hmono _ _ ?_ (hC' ⟨i, j, k⟩ _ _ (hΔ _ (hbS i j) x))
      linarith [hM₂ ⟨⟨i, j, k⟩, rfl⟩, le_max_right 1 (max M₁ M₂), le_max_right M₁ M₂]

end Push

section Transversal

variable {Γ : Type*} [Group Γ] {D : Type u} [DivisionRing D] {ι : Γ →* D}

/-- **Finitely generated kernels from finitely many approximable coefficients.** -/
theorem exists_finset_fg_ker [Group.FG Γ] (hι : CosetIndependent ι)
    (J : MonoidAlgebra ℚ Γ →+* D) (hJ : ∀ g, J (of ℚ Γ g) = ι g)
    (hcoh : ∀ (V : Type u) [AddCommGroup V] [Module D V] (d : Γ → V),
      (∀ g h, d (g * h) = d g + ι g • d h) → ∃ v : V, ∀ g, d g = ι g • v - v) :
    ∃ S : Finset D, ∀ (N : Subgroup Γ) (R : Transversal N ⊤) (ψ : N →* Multiplicative ℤ),
      Function.Surjective ψ →
      (∀ χ ∈ ({ψ, ψ⁻¹} : Set (N →* Multiplicative ℤ)), ∃ (τ : ℝ) (χR : RealChars N),
        0 < τ ∧ (∀ k, χR.1 k = τ * (χ k).toAdd) ∧ ∀ d ∈ S, R.IsApproximable ι χR d) →
      ψ.ker.FG := by
  classical
  obtain ⟨S₀, hS₀⟩ := Group.fg_def.1 ‹Group.FG Γ›
  let s : Fin S₀.card → Γ := fun i => (S₀.equivFin.symm i : Γ)
  have hs : Subgroup.closure (Set.range s) = ⊤ := by
    rw [← hS₀]
    congr 1
    ext g
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (S₀.equivFin.symm i).2,
      fun hg => ⟨S₀.equivFin ⟨g, hg⟩, by simp [s]⟩⟩
  obtain ⟨w, hw⟩ := exists_edge_identity s J hs fun V _ _ d hd => by
    simp only [hJ] at hd ⊢
    exact hcoh V d hd
  choose m b z e he hz hid using hw
  refine ⟨Finset.univ.image w ∪ Finset.univ.biUnion fun i => Finset.univ.image (b i),
    fun N R ψ hψ happ => ?_⟩
  let ρ : Γ → Γ := fun x => (R.exists_rep x (Subgroup.mem_top x)).choose
  have hρ : ∀ x, ρ x ∈ R.reps ∧ x * (ρ x)⁻¹ ∈ N := fun x =>
    (R.exists_rep x (Subgroup.mem_top x)).choose_spec
  have hρu : ∀ x t, t ∈ R.reps → x * t⁻¹ ∈ N → ρ x = t := fun x t ht hxt =>
    R.eq_of_mem _ (hρ x).1 t ht (by
      simpa [mul_assoc] using N.mul_mem (N.inv_mem (hρ x).2) hxt)
  let π : Γ → N := fun x => ⟨x * (ρ x)⁻¹, (hρ x).2⟩
  have hπN : ∀ k : N, π k = k := fun k => Subtype.ext (by
    show (k : Γ) * _ = k
    rw [hρu k 1 R.one_mem_reps (by simp), inv_one, mul_one])
  have hπmul : ∀ x y, π (x * y) = π x * π (ρ x * y) := fun x y => by
    have h : ρ (ρ x * y) = ρ (x * y) := hρu _ _ (hρ _).1 (by
      simpa [mul_assoc] using N.mul_mem (N.inv_mem (hρ x).2) (hρ (x * y)).2)
    exact Subtype.ext (by simp [π, h, mul_assoc])
  -- Schreier's generators
  let σ : Fin S₀.card × Fin R.reps.card → N :=
    fun p => π ((R.reps.equivFin.symm p.2 : Γ) * s p.1)
  suffices hup : ∀ χ ∈ ({ψ, ψ⁻¹} : Set (N →* Multiplicative ℤ)), ∃ L : ℤ, ∀ g h : N,
      0 ≤ (χ g).toAdd → 0 ≤ (χ h).toAdd → Relation.EqvGen (UpperEdge σ χ L) g h from
    fg_ker_of_eqvGen σ ψ hψ (hup ψ (Set.mem_insert _ _))
      (hup ψ⁻¹ (Set.mem_insert_of_mem _ rfl))
  intro χ hχ
  obtain ⟨τ, χR, hτ, hχR, hS⟩ := happ χ hχ
  let φ : Γ → ℤ := fun x => (χ (π x)).toAdd
  have hφ : ∀ x, charEval χR (x * (ρ x)⁻¹) = τ * φ x := fun x => by
    rw [charEval_of_mem χR (hρ x).2, hχR]
  obtain ⟨L, hL⟩ := exists_eqvGen_of_identity s J hs
    ↑(Finset.univ.image w ∪ Finset.univ.biUnion fun i => Finset.univ.image (b i)) w
    (fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ k)))
    (fun i => ⟨m i, b i, z i, e i, he i, hz i, fun j => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩),
      hid i⟩)
    ρ (R.reps.finite_toSet.subset (by rintro _ ⟨x, rfl⟩; exact (hρ x).1)) φ (fun i => by
      obtain ⟨C, hC⟩ := (R.reps.image fun t => φ (t * s i)).bddBelow
      refine ⟨C, fun x => ?_⟩
      have := hC (Finset.mem_image_of_mem _ (hρ x).1)
      simp only [φ, hπmul x (s i), map_mul, toAdd_mul] at this ⊢
      linarith)
    (fun r => R.rowFiltration hι χR (τ * r))
    (fun r r' h => R.rowFiltration_mono hι (mul_le_mul_of_nonneg_left (Int.cast_le.2 h) hτ.le))
    (by
      obtain ⟨r, hr⟩ := R.exists_one_mem_rowFiltration hι (ψ := χR)
      refine ⟨⌊r / τ⌋, R.rowFiltration_mono hι ?_ hr⟩
      rw [← le_div_iff₀' hτ]
      exact Int.floor_le _)
    (fun x r y hy => by
      have := R.map_mul_mem_rowFiltration hι hy (hρ x).2
      rw [hφ, ← mul_add, ← Int.cast_add] at this
      rwa [hJ])
    (fun a => by
      obtain ⟨c, hc⟩ := R.exists_coe_le_cosetVal (ι := ι) (ψ := χR) (J a)
      refine ⟨⌊c / τ⌋, fun r y hy => R.rowFiltration_mono hι ?_ (R.mul_mem_rowFiltration hι hy
        (cosetSpan_le_divClosure bot_le
          (map_mem_cosetSpan_bot J hJ fun g _ => Subgroup.mem_top g)) hc)⟩
      rw [Int.cast_add, mul_add]
      exact add_le_add le_rfl ((le_div_iff₀' hτ).1 (Int.floor_le _)))
    (fun r a ha y hy => by
      have := (R.map_mem_rowFiltration_iff hι J hJ fun g _ => Subgroup.mem_top g).1 ha y hy
        (ρ y) (hρ y).1 (hρ y).2
      rw [hφ] at this
      exact Int.cast_le.1 (le_of_mul_le_mul_left this hτ))
    (fun d hd t ht r => by
      obtain ⟨x, rfl⟩ := ht
      obtain ⟨a, -, ha⟩ := R.exists_sub_map_mem_rowFiltration hι J hJ (hS d hd) (hρ x).1 (τ * r)
      exact ⟨a, by rwa [hJ]⟩)
  refine ⟨L, fun g h hg hh => ?_⟩
  suffices key : ∀ x y, Relation.EqvGen (fun x y => ∃ i, L ≤ φ x ∧ y = x * s i) x y →
      Relation.EqvGen (UpperEdge σ χ L) (π x) (π y) by
    simpa only [hπN] using key g h (hL g h (by simpa [φ, hπN]) (by simpa [φ, hπN]))
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨i, hi, rfl⟩ := hxy
    exact .rel _ _ ⟨(i, R.reps.equivFin ⟨ρ x, (hρ x).1⟩), hi, by simp [σ, hπmul x]⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

end Transversal

end VirtualFibring
