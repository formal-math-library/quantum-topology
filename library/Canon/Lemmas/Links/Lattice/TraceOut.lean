/-
Properties of the conditional expectation that traces out finitely many sites.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Published.Lattice.TraceOut
import Canon.Quantum.PartialTrace

/-!
# Properties of tracing out finitely many sites

The map `Published.Lattice.traceOut` is the identity away from the sites `X`, tensored with the
normalised trace of `X`.

## Main results

* `Published.Lattice.traceOut_mul`: the value at a product of an operator of `X` and an element
  commuting with `X`.
* `Published.Lattice.traceOut_of_disjoint`, `Published.Lattice.traceOut_mul_mul`: the map fixes the
  operators away from `X` and is linear over them.
* `Published.Lattice.traceOut_union`: disjoint sets of sites are traced out one after the other.
* `Published.Lattice.traceOut_volume`, `Published.Lattice.exists_traceOut_eq`: the map on a finite
  volume.
-/

namespace Published.Lattice

open Quantum Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {X Y Λ : Finset V}

/-- The sum that defines the map. -/
theorem traceOut_apply (a : A) : traceOut hι X a = (∏ x ∈ X, (d x : ℂ))⁻¹ •
    ∑ u, ∑ v, ι X (matrixUnit X u v) * a * ι X (matrixUnit X v u) := by
  simp [traceOut, matrixUnit, LinearMap.sum_apply]

/-- The product of the dimensions is the number of configurations. -/
theorem prod_eq_card : ∏ x ∈ X, (d x : ℂ) = Fintype.card (∀ x : X, Fin (d x)) := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort]
  simp

/-- The map is the identity tensored with the normalised trace of `X`: a product `b c` of
an operator `b` of `X` and an element `c` commuting with `X` goes to the trace of `b` times `c`. -/
theorem traceOut_mul (b : VolumeOp d X) {c : A} (hc : ∀ e, Commute c (ι X e)) :
    traceOut hι X (ι X b * c) = ((∏ x ∈ X, (d x : ℂ))⁻¹ * ∑ u, opMatrix b u u) • c := by
  rw [traceOut_apply, Finset.sum_comm, mul_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := congrArg (fun e => ι X e * c) (sum_matrixUnit_mul_mul b v v)
  simp only [map_sum, map_mul, map_smul, map_one, Finset.sum_mul, smul_mul_assoc, one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc, mul_assoc, (hc _).eq, mul_assoc, mul_assoc]

include ι in
/-- No local space of a quasi-local algebra is zero. -/
theorem prod_ne_zero [Nontrivial A] : ∏ x ∈ X, (d x : ℂ) ≠ 0 := by
  rw [prod_eq_card, Nat.cast_ne_zero, Ne, Fintype.card_eq_zero_iff]
  intro h
  have h1 := congrArg (ι X) (sum_matrixUnit_self (d := d) X)
  simp at h1

/-- Elements commuting with the operators of `X` are fixed. -/
theorem traceOut_eq_self {c : A} (hc : ∀ e, Commute c (ι X e)) : traceOut hι X c = c := by
  nontriviality A
  have h := traceOut_mul hι 1 hc
  rw [map_one, one_mul] at h
  rw [h]
  have h1 : ∑ u, opMatrix (1 : VolumeOp d X) u u = Fintype.card (∀ x : X, Fin (d x)) := by
    simp [opMatrix]
  rw [h1, ← prod_eq_card, inv_mul_cancel₀ (prod_ne_zero (ι := ι)), one_smul]

/-- The values commute with the operators of `X`. -/
theorem commute_traceOut (a : A) (b : VolumeOp d X) : Commute (traceOut hι X a) (ι X b) := by
  have h : ∀ w z, Commute (traceOut hι X a) (ι X (matrixUnit X w z)) := fun w z => by
    rw [traceOut_apply]
    refine Commute.smul_left ?_ _
    rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ u, (∑ v, ι X (matrixUnit X u v) * a * ι X (matrixUnit X v u)) *
        ι X (matrixUnit X w z) = if u = w then
          ∑ v, ι X (matrixUnit X w v) * a * ι X (matrixUnit X v z) else 0 := fun u => by
      rw [Finset.sum_mul]
      split_ifs with hu
      · subst hu
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
      · refine Finset.sum_eq_zero fun v _ => ?_
        rw [mul_assoc, ← map_mul, matrixUnit_mul, if_neg hu, map_zero, mul_zero]
    have h2 : ∀ u, ι X (matrixUnit X w z) * (∑ v, ι X (matrixUnit X u v) * a *
        ι X (matrixUnit X v u)) = if u = z then
          ∑ v, ι X (matrixUnit X w v) * a * ι X (matrixUnit X v z) else 0 := fun u => by
      rw [Finset.mul_sum]
      split_ifs with hu
      · subst hu
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
      · refine Finset.sum_eq_zero fun v _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← map_mul, matrixUnit_mul, if_neg (Ne.symm hu), map_zero,
          zero_mul, zero_mul]
    simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [eq_sum_opMatrix_smul_matrixUnit b]
  simp only [map_sum, map_smul]
  exact Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => (h u v).smul_right _

/-- Applying the map twice is applying it once. -/
theorem traceOut_traceOut (a : A) : traceOut hι X (traceOut hι X a) = traceOut hι X a :=
  traceOut_eq_self hι (commute_traceOut hι a)

/-- Operators of volumes away from `X` are fixed. -/
theorem traceOut_of_disjoint (h : Disjoint Y X) (b : VolumeOp d Y) :
    traceOut hι X (ι Y b) = ι Y b :=
  traceOut_eq_self hι fun e => hι.commute_apply h b e

/-- An operator of `X` goes to its normalised trace. -/
theorem traceOut_self (b : VolumeOp d X) :
    traceOut hι X (ι X b) = ((∏ x ∈ X, (d x : ℂ))⁻¹ * ∑ u, opMatrix b u u) • 1 := by
  simpa using traceOut_mul hι b fun e => Commute.one_left _

/-- The map is linear over the elements commuting with `X`. -/
theorem traceOut_mul_mul {b c : A} (hb : ∀ e, Commute b (ι X e)) (hc : ∀ e, Commute c (ι X e))
    (a : A) : traceOut hι X (b * a * c) = b * traceOut hι X a * c := by
  simp only [traceOut_apply, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← (hb _).eq, mul_assoc _ c, (hc _).eq]
  simp only [mul_assoc]

/-- Tracial states take the same value at an element and at its image. -/
theorem tracial_traceOut {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) (a : A) :
    τ (traceOut hι X a) = τ a := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (traceOut hι X a) a]
  have h : ∀ u v, τ (ι X (matrixUnit X u v) * a * ι X (matrixUnit X v u)) =
      τ (ι X (matrixUnit X v v) * a) := fun u v => by
    rw [hτ, ← mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
  simp only [traceOut_apply, map_smul, map_sum, h, Finset.sum_const, Finset.card_univ]
  rw [← map_sum, ← Finset.sum_mul, ← map_sum, sum_matrixUnit_self, map_one, one_mul, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← prod_eq_card, inv_mul_cancel₀ (prod_ne_zero (ι := ι)), one_mul]

/-- An operator of `X` may change sides under the map. -/
theorem traceOut_mul_comm (b : VolumeOp d X) (a : A) :
    traceOut hι X (ι X b * a) = traceOut hι X (a * ι X b) := by
  have h : ∀ w z, traceOut hι X (ι X (matrixUnit X w z) * a) =
      traceOut hι X (a * ι X (matrixUnit X w z)) := fun w z => by
    simp only [traceOut_apply]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ v, ι X (matrixUnit X u v) * (ι X (matrixUnit X w z) * a) * ι X (matrixUnit X v u) =
        if v = w then ι X (matrixUnit X u z) * a * ι X (matrixUnit X w u) else 0 := fun v => by
      rw [← mul_assoc, ← map_mul, matrixUnit_mul]
      split_ifs with h
      · rw [h]
      · simp
    have h2 : ∀ v, ι X (matrixUnit X u v) * (a * ι X (matrixUnit X w z)) * ι X (matrixUnit X v u) =
        if v = z then ι X (matrixUnit X u z) * a * ι X (matrixUnit X w u) else 0 := fun v => by
      rw [mul_assoc, mul_assoc, ← map_mul, matrixUnit_mul]
      split_ifs with h h' h'
      · rw [h, mul_assoc]
      · exact absurd h.symm h'
      · exact absurd h'.symm h
      · simp
    simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [eq_sum_opMatrix_smul_matrixUnit b]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]

include hι in
/-- The matrix units of a union of disjoint volumes are products. -/
theorem matrixUnit_union (h : Disjoint X Y) (u v : ∀ x : (X ∪ Y : Finset V), Fin (d x)) :
    ∃ (a : VolumeOp d X) (b : VolumeOp d Y),
      ι (X ∪ Y) (matrixUnit (X ∪ Y) u v) = ι X a * ι Y b := by
  have h1 : matrixUnit (X ∪ Y) u v = productOp fun x => Matrix.single (u x) (v x) 1 := by
    refine opMatrix_injective (Matrix.ext fun a b => ?_)
    rw [opMatrix_matrixUnit, opMatrix_productOp]
    simp only [Matrix.single_apply, Fintype.prod_boole, funext_iff, forall_and]
  exact ⟨_, _, by rw [h1, productOp_eq_mul Finset.subset_union_left Finset.subset_union_right h rfl,
    map_mul, hι.apply_includeOp, hι.apply_includeOp]⟩

/-- Tracing out part of a volume first changes nothing. -/
theorem traceOut_traceOut_of_subset (h : X ⊆ Λ) (a : A) :
    traceOut hι Λ (traceOut hι X a) = traceOut hι Λ a := by
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim _ _
  have h1 : ∀ u v, traceOut hι Λ (ι X (matrixUnit X u v) * a * ι X (matrixUnit X v u)) =
      traceOut hι Λ (ι X (matrixUnit X v v) * a) := fun u v => by
    rw [← hι.apply_includeOp h (matrixUnit X v u), ← traceOut_mul_comm, hι.apply_includeOp h,
      ← mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
  rw [traceOut_apply hι (X := X)]
  simp only [map_smul, map_sum, h1, Finset.sum_const, Finset.card_univ]
  rw [← map_sum, ← Finset.sum_mul, ← map_sum, sum_matrixUnit_self, map_one, one_mul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← prod_eq_card, inv_mul_cancel₀ (prod_ne_zero (ι := ι)),
    one_smul]

/-- Tracing out the union of two disjoint sets is tracing out one after the other, so the
map is the product of those of the single sites. -/
theorem traceOut_union (h : Disjoint X Y) (a : A) :
    traceOut hι (X ∪ Y) a = traceOut hι X (traceOut hι Y a) := by
  have hY : ∀ b, Commute (traceOut hι X (traceOut hι Y a)) (ι Y b) := fun b => by
    rw [traceOut_apply]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun u _ => Commute.sum_left _ _ _ fun v _ =>
      ?_) _
    exact ((hι.commute_apply h _ _).mul_left (commute_traceOut hι a b)).mul_left
      (hι.commute_apply h _ _)
  rw [← traceOut_traceOut_of_subset hι (Finset.subset_union_right (s₁ := X)),
    ← traceOut_traceOut_of_subset hι (Finset.subset_union_left (s₂ := Y))]
  refine traceOut_eq_self hι fun e => ?_
  rw [eq_sum_opMatrix_smul_matrixUnit e]
  simp only [map_sum, map_smul]
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  obtain ⟨b, c, hbc⟩ := matrixUnit_union hι h u v
  rw [hbc]
  exact ((commute_traceOut hι _ b).mul_right (hY c)).smul_right _

/-- A configuration changed on the sites of `X`. -/
def change (w : ∀ x : Λ, Fin (d x)) (v : ∀ x : X, Fin (d x)) (x : Λ) : Fin (d x) :=
  if h : (x : V) ∈ X then v ⟨x, h⟩ else w x

/-- The entries of the sum over the matrix units of `X` in a larger volume. -/
theorem sum_matrixUnit_entry (h : X ⊆ Λ) (a : VolumeOp d Λ) (w z : ∀ x : Λ, Fin (d x)) :
    opMatrix (∑ u, ∑ v, includeOp h (matrixUnit X u v) * a * includeOp h (matrixUnit X v u)) w z =
      if ∀ x : Λ, (x : V) ∈ X → w x = z x then
        ∑ v : ∀ x : X, Fin (d x), opMatrix a (change w v) (change z v) else 0 := by
  have h1 : ∀ (b : VolumeOp d Λ) (u v : ∀ x : X, Fin (d x)) (w z : ∀ x : Λ, Fin (d x)),
      opMatrix (includeOp h (matrixUnit X u v) * b) w z =
      if (fun x : X => w ⟨x, h x.2⟩) = u then opMatrix b (change w v) z else 0 := by
    intro b u v w z
    rw [opMatrix, map_mul, Matrix.mul_apply, Finset.sum_eq_single (change w v)]
    · change opMatrix _ _ _ * opMatrix _ _ _ = _
      rw [opMatrix_includeOp, if_pos fun i hi => by simp [change, hi], opMatrix_matrixUnit]
      have : (fun i : X => change (Λ := Λ) w v ⟨i, h i.2⟩) = v := by
        funext i
        simp [change]
      rw [this]
      simp only [Matrix.single_apply, and_true, ite_mul, one_mul, zero_mul, eq_comm (a := u)]
    · intro s _ hs
      change opMatrix _ _ _ * _ = 0
      rw [opMatrix_includeOp]
      split_ifs with h2
      · rw [opMatrix_matrixUnit, Matrix.single_apply, if_neg, zero_mul]
        rintro ⟨-, h3⟩
        refine hs (funext fun i => ?_)
        by_cases hi : (i : V) ∈ X
        · rw [change, dif_pos hi, h3]
        · rw [change, dif_neg hi, h2 i hi]
      · rw [zero_mul]
    · simp
  have h2 : ∀ (b : VolumeOp d Λ) (u v : ∀ x : X, Fin (d x)) (w z : ∀ x : Λ, Fin (d x)),
      opMatrix (b * includeOp h (matrixUnit X v u)) w z =
      if (fun x : X => z ⟨x, h x.2⟩) = u then opMatrix b w (change z v) else 0 := by
    intro b u v w z
    rw [opMatrix, map_mul, Matrix.mul_apply, Finset.sum_eq_single (change z v)]
    · change opMatrix _ _ _ * opMatrix _ _ _ = _
      rw [opMatrix_includeOp, if_pos fun i hi => by simp [change, hi], opMatrix_matrixUnit]
      have : (fun i : X => change (Λ := Λ) z v ⟨i, h i.2⟩) = v := by
        funext i
        simp [change]
      rw [this]
      simp only [Matrix.single_apply, true_and, mul_ite, mul_one, mul_zero, eq_comm (a := u)]
    · intro s _ hs
      change _ * opMatrix _ _ _ = 0
      rw [opMatrix_includeOp]
      split_ifs with h2
      · rw [opMatrix_matrixUnit, Matrix.single_apply, if_neg, mul_zero]
        rintro ⟨h3, -⟩
        refine hs (funext fun i => ?_)
        by_cases hi : (i : V) ∈ X
        · rw [change, dif_pos hi, h3]
        · rw [change, dif_neg hi, h2 i hi]
      · rw [mul_zero]
    · simp
  have h3 : ∀ (F : (∀ x : X, Fin (d x)) → (∀ x : X, Fin (d x)) → VolumeOp d Λ),
      opMatrix (∑ u, ∑ v, F u v) w z = ∑ u, ∑ v, opMatrix (F u v) w z := fun F => by
    simp [opMatrix, Matrix.sum_apply]
  simp only [h3, h2, h1]
  split_ifs with h4
  · have h5 : (fun x : X => w ⟨x, h x.2⟩) = fun x : X => z ⟨x, h x.2⟩ :=
      funext fun x => h4 ⟨x, h x.2⟩ x.2
    rw [h5, Finset.sum_eq_single fun x : X => z ⟨x, h x.2⟩]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  · refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h5 h6
    · exact absurd (fun (x : Λ) hx => congrFun (h6.trans h5.symm) ⟨x.1, hx⟩) h4
    · rfl
    · rfl

/-- On the operators of a finite volume the map is the normalised partial trace over the
sites of `X`, tensored with the identity of these sites. -/
theorem traceOut_volume (h : X ⊆ Λ) (a : VolumeOp d Λ) :
    traceOut hι X (ι Λ a) = ι Λ ((∏ x ∈ X, (d x : ℂ))⁻¹ • localOpOn ({x | (x : V) ∉ X} : Finset Λ)
      (partialTraceOut ({x | (x : V) ∉ X} : Finset Λ) a)) := by
  rw [traceOut_apply, map_smul]
  congr 1
  simp only [← hι.apply_includeOp h, ← map_mul, ← map_sum]
  congr 1
  refine opMatrix_injective (Matrix.ext fun w z => ?_)
  have h1 : ∀ M, opMatrix (d := d) (X := Λ) (Matrix.toEuclideanCLM (𝕜 := ℂ) M) = M :=
    fun M => StarAlgEquiv.symm_apply_apply _ _
  rw [sum_matrixUnit_entry, localOpOn, h1, Matrix.of_apply]
  refine if_congr (forall_congr' fun x => ?_) ?_ rfl
  · simp
  · rw [partialTraceOut, Matrix.of_apply]
    let e : (∀ x : X, Fin (d x)) ≃
        ∀ i : {x : Λ // x ∉ ({x | (x : V) ∉ X} : Finset Λ)}, Fin (d i.1) :=
      { toFun := fun v i => v ⟨i.1, by simpa using i.2⟩
        invFun := fun v x => v ⟨⟨x, h x.2⟩, by simp⟩
        left_inv := fun v => rfl
        right_inv := fun v => rfl }
    refine Fintype.sum_equiv e _ _ fun v => ?_
    have h2 : ∀ w : ∀ x : Λ, Fin (d x), change w v = (Equiv.piEquivPiSubtypeProd
        (· ∈ ({x | (x : V) ∉ X} : Finset Λ)) fun x : Λ => Fin (d x)).symm (fun x => w x, e v) := by
      intro w
      refine ((Equiv.symm_apply_eq _).2 (Prod.ext (funext fun x => ?_) (funext fun x => ?_))).symm
      · have hx : (x.1 : V) ∉ X := by simpa using x.2
        rw [Equiv.piEquivPiSubtypeProd_apply]
        change w x.1 = change w v x.1
        rw [change, dif_neg hx]
      · have hx : (x.1 : V) ∈ X := by simpa using x.2
        rw [Equiv.piEquivPiSubtypeProd_apply]
        change v ⟨x.1, hx⟩ = change w v x.1
        rw [change, dif_pos hx]
    rw [h2, h2]
    rfl

/-- The map sends the operators of a finite volume `Λ` to those of the sites of `Λ` outside `X`. -/
theorem exists_traceOut_eq (h : X ⊆ Λ) (a : VolumeOp d Λ) :
    ∃ b : VolumeOp d (Λ \ X), traceOut hι X (ι Λ a) = ι (Λ \ X) b := by
  have h1 : ∀ M, ∃ b, localOpOn ({x | (x : V) ∉ X} : Finset Λ) M =
      includeOp (d := d) (Finset.sdiff_subset : Λ \ X ⊆ Λ) b := fun M => by
    refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v =>
      M (fun i => u ⟨i.1, Finset.mem_sdiff.2 ⟨i.1.2, (Finset.mem_filter.1 i.2).2⟩⟩)
        (fun i => v ⟨i.1, Finset.mem_sdiff.2 ⟨i.1.2, (Finset.mem_filter.1 i.2).2⟩⟩)), ?_⟩
    refine opMatrix_injective (Matrix.ext fun w z => ?_)
    rw [opMatrix_includeOp, localOpOn]
    simp only [opMatrix, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
    exact if_congr (forall_congr' fun x => by simp) rfl rfl
  obtain ⟨b, hb⟩ := h1 (partialTraceOut ({x | (x : V) ∉ X} : Finset Λ) a)
  exact ⟨(∏ x ∈ X, (d x : ℂ))⁻¹ • b, by
    rw [traceOut_volume hι h, hb, map_smul, hι.apply_includeOp, map_smul]⟩

/-- Tracing out no site changes nothing. -/
theorem traceOut_empty (a : A) : traceOut hι ∅ a = a :=
  traceOut_eq_self hι fun e => by
    rw [eq_sum_opMatrix_smul_matrixUnit e]
    have h : ∀ u v, matrixUnit (d := d) ∅ u v = 1 := fun u v => by
      rw [← sum_matrixUnit_self, Fintype.sum_subsingleton _ u, Subsingleton.elim v u]
    simp only [h, map_sum, map_smul, map_one]
    exact Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ =>
      (Commute.one_right a).smul_right _

end Published.Lattice
