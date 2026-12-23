/-
Chain homotopy equivalences of based graded complexes, written as matrices.
-/
import Canon.Lemmas.Homology.GradedCancellation
import Canon.Lemmas.GradedModule.Free
import Mathlib.Algebra.Homology.Homotopy

/-!
# Chain homotopy equivalences of based graded complexes

Let `K` be a graded commutative ring and `G` a finite type of generators, each with a height and a
degree, packed as `gr g : ℤ × ℤ`.  A square matrix on `G` with square zero whose entries raise the
height by one and are homogeneous of the drop of the degree is the differential of a complex of
free graded modules.  This file treats chain homotopy equivalences of such complexes as
identities between matrices, gives the equivalences from cancelling a matching with unit
coefficients and from changes of generators by bijections and units, and turns an equivalence of
matrices into a homotopy equivalence of cochain complexes of graded modules.

## Main definitions and results

* `GradedMatrix.IsHomogeneous`: matrices raising the height by a fixed number and keeping the
  degree.
* `GradedMatrix.IsHomotopyEquivalent`: homotopy equivalence of based graded complexes, an
  equivalence relation (`refl`, `symm`, `trans`).
* `GradedMatrix.IsHomotopyEquivalent.of_matching`: cancellation of a matching.
* `GradedMatrix.complex`: the cochain complex of graded modules of a matrix, and
  `GradedMatrix.IsHomotopyEquivalent.nonempty_homotopyEquiv`.
-/

universe u w

open CategoryTheory Matrix

namespace GradedMatrix

variable {K : Type u} [CommRing K] {σ : Type w} [SetLike σ K] [AddSubgroupClass σ K]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

section Homogeneous

variable {G G' G'' : Type*}

/-- A matrix between generators with a height and a degree is homogeneous of height `k` when
its entry at `x`, `y` is homogeneous of the degree of `x` minus the degree of `y` and vanishes
unless the height of `y` is that of `x` plus `k`. -/
def IsHomogeneous (gr : G → ℤ × ℤ) (gr' : G' → ℤ × ℤ) (k : ℤ) (P : Matrix G G' K) : Prop :=
  ∀ x y, P x y ∈ 𝒜 ((gr x).2 - (gr' y).2) ∧ (P x y ≠ 0 → (gr' y).1 = (gr x).1 + k)

variable {𝒜} {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ} {gr'' : G'' → ℤ × ℤ} {k l : ℤ}

omit [GradedRing 𝒜] in
/-- The zero matrix is homogeneous of every height. -/
theorem isHomogeneous_zero : IsHomogeneous 𝒜 gr gr' k (0 : Matrix G G' K) :=
  fun _ _ => ⟨zero_mem _, fun h => absurd rfl h⟩

/-- The identity matrix is homogeneous of height zero. -/
theorem isHomogeneous_one [DecidableEq G] : IsHomogeneous 𝒜 gr gr 0 (1 : Matrix G G K) := by
  intro x y
  by_cases h : x = y
  · subst h
    rw [Matrix.one_apply_eq, sub_self]
    exact ⟨SetLike.GradedOne.one_mem, fun _ => (add_zero _).symm⟩
  · rw [Matrix.one_apply_ne h]
    exact ⟨zero_mem _, fun h => absurd rfl h⟩

omit [GradedRing 𝒜] in
/-- The negative of a homogeneous matrix is homogeneous. -/
theorem IsHomogeneous.neg {P : Matrix G G' K} (h : IsHomogeneous 𝒜 gr gr' k P) :
    IsHomogeneous 𝒜 gr gr' k (-P) :=
  fun x y => ⟨neg_mem (h x y).1, fun hne => (h x y).2 fun h0 => hne (by simp [h0])⟩

omit [GradedRing 𝒜] in
/-- A sum of homogeneous matrices is homogeneous. -/
theorem IsHomogeneous.add {P Q : Matrix G G' K} (h : IsHomogeneous 𝒜 gr gr' k P)
    (h' : IsHomogeneous 𝒜 gr gr' k Q) : IsHomogeneous 𝒜 gr gr' k (P + Q) :=
  fun x y => ⟨add_mem (h x y).1 (h' x y).1, fun hne => by
    by_contra hk
    have hP : P x y = 0 := by_contra fun hP => hk ((h x y).2 hP)
    have hQ : Q x y = 0 := by_contra fun hQ => hk ((h' x y).2 hQ)
    exact hne (by simp [hP, hQ])⟩

/-- A product of homogeneous matrices is homogeneous, the heights adding up. -/
theorem IsHomogeneous.mul [Fintype G'] {P : Matrix G G' K} {Q : Matrix G' G'' K}
    (h : IsHomogeneous 𝒜 gr gr' k P) (h' : IsHomogeneous 𝒜 gr' gr'' l Q) {m : ℤ}
    (hm : k + l = m) : IsHomogeneous 𝒜 gr gr'' m (P * Q) := by
  intro x z
  refine ⟨?_, fun hne => ?_⟩
  · rw [Matrix.mul_apply]
    refine sum_mem fun y _ => ?_
    have := SetLike.mul_mem_graded (h x y).1 (h' y z).1
    rwa [sub_add_sub_cancel] at this
  · rw [Matrix.mul_apply] at hne
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [(h' y z).2 (right_ne_zero_of_mul hy), (h x y).2 (left_ne_zero_of_mul hy), add_assoc, hm]

omit [AddSubgroupClass σ K] [GradedRing 𝒜] in
/-- Adding constants to all heights and all degrees keeps a homogeneous matrix homogeneous. -/
theorem IsHomogeneous.shift {P : Matrix G G' K} (h : IsHomogeneous 𝒜 gr gr' k P) (c : ℤ × ℤ) :
    IsHomogeneous 𝒜 (fun x => gr x + c) (fun y => gr' y + c) k P := by
  intro x y
  refine ⟨?_, fun hne => ?_⟩
  · rw [Prod.snd_add, Prod.snd_add, add_sub_add_right_eq_sub]
    exact (h x y).1
  · rw [Prod.fst_add, Prod.fst_add, (h x y).2 hne]
    ring

omit [AddSubgroupClass σ K] [GradedRing 𝒜] in
/-- A value `1` at one generator is supported in the height of that generator. -/
theorem single_one_supp {T : Type*} [DecidableEq T] (gT : T → ℤ × ℤ) (a b : T)
    (h : (Pi.single a (1 : K) : T → K) b ≠ 0) : (gT b).1 = (gT a).1 := by
  by_cases hab : b = a
  · rw [hab]
  · rw [Pi.single_eq_of_ne hab] at h
    exact absurd rfl h

/-- The value `1` at one generator is homogeneous of the difference of the degrees. -/
theorem single_one_mem {T : Type*} [DecidableEq T] (gT : T → ℤ × ℤ) (a b : T) :
    (Pi.single a (1 : K) : T → K) b ∈ 𝒜 ((gT a).2 - (gT b).2) := by
  by_cases hab : b = a
  · subst hab
    rw [Pi.single_eq_same, sub_self]
    exact SetLike.GradedOne.one_mem
  · rw [Pi.single_eq_of_ne hab]
    exact zero_mem _

end Homogeneous

section Equivalence

variable {G G' G'' : Type*} [Fintype G] [Fintype G'] [Fintype G''] [DecidableEq G]
  [DecidableEq G'] [DecidableEq G'']

/-- Two based graded complexes are homotopy equivalent when there are homogeneous matrices `P`
and `Q` of height zero between their generators that commute with the differentials and whose
composites differ from the identities by the boundaries of homogeneous matrices of height
`-1`. -/
def IsHomotopyEquivalent (gr : G → ℤ × ℤ) (M : Matrix G G K) (gr' : G' → ℤ × ℤ)
    (M' : Matrix G' G' K) : Prop :=
  ∃ (P : Matrix G G' K) (Q : Matrix G' G K) (H : Matrix G G K) (H' : Matrix G' G' K),
    IsHomogeneous 𝒜 gr gr' 0 P ∧ IsHomogeneous 𝒜 gr' gr 0 Q ∧
    IsHomogeneous 𝒜 gr gr (-1) H ∧ IsHomogeneous 𝒜 gr' gr' (-1) H' ∧
    M * P = P * M' ∧ M' * Q = Q * M ∧
    P * Q = 1 + (M * H + H * M) ∧ Q * P = 1 + (M' * H' + H' * M')

variable {𝒜} {gr : G → ℤ × ℤ} {M : Matrix G G K} {gr' : G' → ℤ × ℤ} {M' : Matrix G' G' K}
  {gr'' : G'' → ℤ × ℤ} {M'' : Matrix G'' G'' K}

/-- A based graded complex is homotopy equivalent to itself. -/
theorem IsHomotopyEquivalent.refl (gr : G → ℤ × ℤ) (M : Matrix G G K) :
    IsHomotopyEquivalent 𝒜 gr M gr M :=
  ⟨1, 1, 0, 0, isHomogeneous_one, isHomogeneous_one, isHomogeneous_zero, isHomogeneous_zero,
    by simp, by simp, by simp, by simp⟩

omit [AddSubgroupClass σ K] [GradedRing 𝒜] in
/-- Homotopy equivalence of based graded complexes is symmetric. -/
theorem IsHomotopyEquivalent.symm (h : IsHomotopyEquivalent 𝒜 gr M gr' M') :
    IsHomotopyEquivalent 𝒜 gr' M' gr M := by
  obtain ⟨P, Q, H, H', hP, hQ, hH, hH', h1, h2, h3, h4⟩ := h
  exact ⟨Q, P, H', H, hQ, hP, hH', hH, h2, h1, h4, h3⟩

/-- Homotopy equivalence of based graded complexes is transitive. -/
theorem IsHomotopyEquivalent.trans (h : IsHomotopyEquivalent 𝒜 gr M gr' M')
    (h' : IsHomotopyEquivalent 𝒜 gr' M' gr'' M'') :
    IsHomotopyEquivalent 𝒜 gr M gr'' M'' := by
  obtain ⟨P, Q, H, K₁, hP, hQ, hH, hK₁, h1, h2, h3, h4⟩ := h
  obtain ⟨P', Q', H', K₂, hP', hQ', hH', hK₂, h1', h2', h3', h4'⟩ := h'
  refine ⟨P * P', Q' * Q, H + P * H' * Q, K₂ + Q' * K₁ * P',
    hP.mul hP' (add_zero 0), hQ'.mul hQ (add_zero 0),
    hH.add ((hP.mul hH' (zero_add _)).mul hQ (add_zero _)),
    hK₂.add ((hQ'.mul hK₁ (zero_add _)).mul hP' (add_zero _)), ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h1', Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h2', Matrix.mul_assoc, h2, Matrix.mul_assoc]
  · calc P * P' * (Q' * Q) = P * (P' * Q') * Q := by simp only [Matrix.mul_assoc]
      _ = P * Q + ((P * M') * H' * Q + P * H' * (M' * Q)) := by
        rw [h3']
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 + (M * (H + P * H' * Q) + (H + P * H' * Q) * M) := by
        rw [← h1, h2, h3]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
  · calc Q' * Q * (P * P') = Q' * (Q * P) * P' := by simp only [Matrix.mul_assoc]
      _ = Q' * P' + ((Q' * M') * K₁ * P' + Q' * K₁ * (M' * P')) := by
        rw [h4]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 + (M'' * (K₂ + Q' * K₁ * P') + (K₂ + Q' * K₁ * P') * M'') := by
        rw [← h2', h1', h4']
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel

omit [AddSubgroupClass σ K] [GradedRing 𝒜] in
/-- Adding the same constants to the heights and the degrees of both complexes keeps them
homotopy equivalent. -/
theorem IsHomotopyEquivalent.shift (h : IsHomotopyEquivalent 𝒜 gr M gr' M') (c : ℤ × ℤ) :
    IsHomotopyEquivalent 𝒜 (fun x => gr x + c) M (fun x => gr' x + c) M' := by
  obtain ⟨P, Q, H, H', hP, hQ, hH, hH', h1, h2, h3, h4⟩ := h
  exact ⟨P, Q, H, H', hP.shift c, hQ.shift c, hH.shift c, hH'.shift c, h1, h2, h3, h4⟩

omit [GradedRing 𝒜] in
/-- **Change of generators.**  A bijection `β` of the generators that keeps heights and degrees
and units `ε` of degree zero that carry one differential to the other give a homotopy
equivalence of the based graded complexes. -/
theorem IsHomotopyEquivalent.of_reindex (β : G' ≃ G) (ε : G' → Kˣ)
    (hε : ∀ x, (ε x : K) ∈ 𝒜 0) (hε' : ∀ x, (((ε x)⁻¹ : Kˣ) : K) ∈ 𝒜 0)
    (hgr : ∀ x, gr (β x) = gr' x)
    (h : ∀ x y, M (β x) (β y) * (ε y : K) = (ε x : K) * M' x y) :
    IsHomotopyEquivalent 𝒜 gr M gr' M' := by
  let P : Matrix G G' K := Matrix.of fun g x => if g = β x then (ε x : K) else 0
  let Q : Matrix G' G K := Matrix.of fun x g => if g = β x then (((ε x)⁻¹ : Kˣ) : K) else 0
  have hMP : M * P = P * M' := by
    ext g y
    obtain ⟨x, rfl⟩ := β.surjective g
    simp [P, Matrix.mul_apply, h x y]
  have hPQ : P * Q = 1 := by
    ext g g'
    obtain ⟨x, rfl⟩ := β.surjective g
    obtain ⟨x', rfl⟩ := β.surjective g'
    by_cases hxx : x = x'
    · subst hxx
      simp [P, Q, Matrix.mul_apply]
    · simp [P, Q, Matrix.mul_apply, hxx]
  have hQP : Q * P = 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [P, Q, Matrix.mul_apply]
    · simp [P, Q, Matrix.mul_apply, hxy, β.injective.eq_iff, eq_comm]
  refine ⟨P, Q, 0, 0, fun g x => ?_, fun x g => ?_, isHomogeneous_zero, isHomogeneous_zero,
    hMP, ?_, by simp [hPQ], by simp [hQP]⟩
  · by_cases hg : g = β x
    · subst hg
      simp only [P, Matrix.of_apply, if_true, hgr, sub_self]
      exact ⟨hε x, fun _ => (add_zero _).symm⟩
    · simp only [P, Matrix.of_apply, if_neg hg]
      exact ⟨zero_mem _, fun h0 => absurd rfl h0⟩
  · by_cases hg : g = β x
    · subst hg
      simp only [Q, Matrix.of_apply, if_true, hgr, sub_self]
      exact ⟨hε' x, fun _ => (add_zero _).symm⟩
    · simp only [Q, Matrix.of_apply, if_neg hg]
      exact ⟨zero_mem _, fun h0 => absurd rfl h0⟩
  · calc M' * Q = Q * P * (M' * Q) := by rw [hQP, Matrix.one_mul]
      _ = Q * (P * M') * Q := by simp only [Matrix.mul_assoc]
      _ = Q * M * (P * Q) := by rw [← hMP]; simp only [Matrix.mul_assoc]
      _ = Q * M := by rw [hPQ, Matrix.mul_one]

/-- An integer sign is homogeneous of degree zero, and so is its inverse. -/
theorem signUnit_mem (a : ℤ) (ha : a * a = 1) :
    ((Cancellation.signUnit K a ha : Kˣ) : K) ∈ 𝒜 0 ∧
      (((Cancellation.signUnit K a ha)⁻¹ : Kˣ) : K) ∈ 𝒜 0 :=
  ⟨SetLike.intCast_mem_graded 𝒜 _, SetLike.intCast_mem_graded 𝒜 _⟩

/-- **Cancellation of a matching.**  If the generators are divided by `e` into two families
matched with unit coefficients of degree zero, the second one height above the first and of the
same degree, and a third family, the complex is homotopy equivalent to the third family with
the reduced differential. -/
theorem IsHomotopyEquivalent.of_matching {κ W : Type*} [Fintype κ] [DecidableEq κ] [Fintype W]
    [DecidableEq W] (hM : IsHomogeneous 𝒜 gr gr 1 M) (hsq : M * M = 0) (e : κ ⊕ κ ⊕ W ≃ G)
    (ε : κ → Kˣ) (hε0 : ∀ k, (((ε k)⁻¹ : Kˣ) : K) ∈ 𝒜 0)
    (hε : ∀ k k', M (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : K) else 0)
    (hpair : ∀ k, gr (e (Sum.inr (Sum.inl k))) =
      ((gr (e (Sum.inl k))).1 + 1, (gr (e (Sum.inl k))).2))
    (B : Matrix W W K)
    (hB : ∀ w w', B w w' = M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (((ε k)⁻¹ : Kˣ) : K) *
        M (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) :
    IsHomotopyEquivalent 𝒜 gr M (fun w => gr (e (Sum.inr (Sum.inr w)))) B := by
  set ψ : Matrix κ κ K := Matrix.diagonal fun k => (((ε k)⁻¹ : Kˣ) : K) with hψdef
  have h₁ := Cancellation.matching_mul_diagonal M e ε hε
  have h₂ := Cancellation.matching_diagonal_mul M e ε hε
  have hred : Cancellation.redMatrix M e ψ = B := Cancellation.redMatrix_diagonal M e ε B hB
  have hdegψ : ∀ v u, ψ v u ∈ 𝒜 ((gr (e (Sum.inr (Sum.inl v)))).2 - (gr (e (Sum.inl u))).2) := by
    intro v u
    by_cases hvu : v = u
    · subst hvu
      rw [hψdef, Matrix.diagonal_apply_eq, hpair, sub_self]
      exact hε0 v
    · rw [hψdef, Matrix.diagonal_apply_ne _ hvu]
      exact zero_mem _
  have hhtψ : ∀ v u, ψ v u ≠ 0 →
      (gr (e (Sum.inr (Sum.inl v)))).1 = (fun i : ℤ => i + 1) (gr (e (Sum.inl u))).1 := by
    intro v u h
    by_cases hvu : v = u
    · subst hvu
      rw [hpair]
    · rw [hψdef, Matrix.diagonal_apply_ne _ hvu] at h
      exact absurd rfl h
  have hinj : Function.Injective fun i : ℤ => i + 1 := add_left_injective 1
  have hsupp : ∀ x y, M x y ≠ 0 → (gr y).1 = (fun i : ℤ => i + 1) (gr x).1 := fun x y =>
    (hM x y).2
  let P : Matrix G W K := LinearMap.toMatrixRight' (Cancellation.matrixProj M e ψ)
  let Q : Matrix W G K := LinearMap.toMatrixRight' (Cancellation.matrixIncl M e ψ)
  let H : Matrix G G K := LinearMap.toMatrixRight' (Cancellation.matrixHtpy (ιW := W) e ψ)
  have vP : ∀ x, x ᵥ* P = Cancellation.matrixProj M e ψ x := fun x =>
    congrArg (fun F : (G → K) →ₗ[K] W → K => F x)
      (LinearMap.toMatrixRight'.symm_apply_apply _)
  have vQ : ∀ x, x ᵥ* Q = Cancellation.matrixIncl M e ψ x := fun x =>
    congrArg (fun F : (W → K) →ₗ[K] G → K => F x)
      (LinearMap.toMatrixRight'.symm_apply_apply _)
  have vH : ∀ x, x ᵥ* H = Cancellation.matrixHtpy (ιW := W) e ψ x := fun x =>
    congrArg (fun F : (G → K) →ₗ[K] G → K => F x)
      (LinearMap.toMatrixRight'.symm_apply_apply _)
  have eP : ∀ g w, P g w = Cancellation.matrixProj M e ψ (Pi.single g 1) w := fun g w => by
    rw [← vP, Matrix.single_one_vecMul]
    rfl
  have eQ : ∀ w g, Q w g = Cancellation.matrixIncl M e ψ (Pi.single w 1) g := fun w g => by
    rw [← vQ, Matrix.single_one_vecMul]
    rfl
  have eH : ∀ g g', H g g' = Cancellation.matrixHtpy (ιW := W) e ψ (Pi.single g 1) g' :=
    fun g g' => by
      rw [← vH, Matrix.single_one_vecMul]
      rfl
  refine ⟨P, Q, -H, 0, fun g w => ⟨?_, fun hne => ?_⟩, fun w g => ⟨?_, fun hne => ?_⟩,
    IsHomogeneous.neg fun g g' => ⟨?_, fun hne => ?_⟩, isHomogeneous_zero, ?_, ?_, ?_, ?_⟩
  · rw [eP, Cancellation.matrixProj_apply]
    refine sub_mem (single_one_mem gr g _) (sum_mem fun u _ => ?_)
    have h1 : (∑ v, (Pi.single g (1 : K) : G → K) (e (Sum.inr (Sum.inl v))) * ψ v u) ∈
        𝒜 ((gr g).2 - (gr (e (Sum.inl u))).2) := sum_mem fun v _ => by
      have h0 := SetLike.mul_mem_graded (single_one_mem gr g (e (Sum.inr (Sum.inl v)))) (hdegψ v u)
      rwa [sub_add_sub_cancel] at h0
    have h2 := SetLike.mul_mem_graded h1
      (hM (e (Sum.inl u)) (e (Sum.inr (Sum.inr w)))).1
    rwa [sub_add_sub_cancel] at h2
  · rw [eP] at hne
    rw [add_zero]
    exact Cancellation.deg_of_matrixProj_ne_zero M e ψ (fun x => (gr x).1) (fun i : ℤ => i + 1) hsupp hhtψ
      (fun x hx => single_one_supp gr g x hx) hne
  · rw [eQ]
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with u | v | w'
    · rw [Cancellation.matrixIncl_apply_inl]
      refine neg_mem (sum_mem fun v _ => ?_)
      have h1 : (∑ w', (Pi.single w (1 : K) : W → K) w' *
          M (e (Sum.inr (Sum.inr w'))) (e (Sum.inr (Sum.inl v)))) ∈
          𝒜 ((gr (e (Sum.inr (Sum.inr w)))).2 - (gr (e (Sum.inr (Sum.inl v)))).2) :=
        sum_mem fun w' _ => by
          have h0 := SetLike.mul_mem_graded
            (single_one_mem (fun x => gr (e (Sum.inr (Sum.inr x)))) w w')
            (hM (e (Sum.inr (Sum.inr w'))) (e (Sum.inr (Sum.inl v)))).1
          rwa [sub_add_sub_cancel] at h0
      have h2 := SetLike.mul_mem_graded h1 (hdegψ v u)
      rwa [sub_add_sub_cancel] at h2
    · rw [Cancellation.matrixIncl_apply_inr_inl]
      exact zero_mem _
    · rw [Cancellation.matrixIncl_apply_inr_inr]
      exact single_one_mem (fun x => gr (e (Sum.inr (Sum.inr x)))) w w'
  · rw [eQ] at hne
    rw [add_zero]
    exact Cancellation.deg_of_matrixIncl_ne_zero M e ψ (fun x => (gr x).1) (fun i : ℤ => i + 1) hinj hsupp hhtψ
      (fun x hx => single_one_supp (fun x => gr (e (Sum.inr (Sum.inr x)))) w x hx) hne
  · rw [eH]
    obtain ⟨t, rfl⟩ := e.surjective g'
    rcases t with u | t
    · rw [Cancellation.matrixHtpy_apply_inl]
      refine sum_mem fun v _ => ?_
      have h0 := SetLike.mul_mem_graded (single_one_mem gr g (e (Sum.inr (Sum.inl v)))) (hdegψ v u)
      rwa [sub_add_sub_cancel] at h0
    · rw [Cancellation.matrixHtpy_apply_inr]
      exact zero_mem _
  · rw [eH] at hne
    exact Cancellation.deg_of_matrixHtpy_ne_zero e ψ (fun x => (gr x).1) (fun i : ℤ => i + 1) hinj hhtψ
      (fun x hx => by
        show (gr x).1 = (gr g).1 + -1 + 1
        rw [single_one_supp gr g x hx]
        ring) hne
  · refine Matrix.ext_iff_vecMul.2 fun x => ?_
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vP, vP, ← hred]
    exact Cancellation.matrixProj_vecMul M e ψ hsq h₁ h₂ x
  · refine Matrix.ext_iff_vecMul.2 fun x => ?_
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vQ, vQ, ← hred]
    exact Cancellation.matrixIncl_vecMul M e ψ hsq h₁ h₂ x
  · refine Matrix.ext_iff_vecMul.2 fun x => ?_
    rw [← Matrix.vecMul_vecMul, vP, vQ, Cancellation.matrixIncl_matrixProj M e ψ hsq h₁ h₂ x,
      Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_add, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.vecMul_neg, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vH,
      vH]
    abel
  · refine Matrix.ext_iff_vecMul.2 fun y => ?_
    rw [← Matrix.vecMul_vecMul, vQ, vP, Cancellation.matrixProj_matrixIncl]
    simp

end Equivalence

section Complex

variable {G G' G'' : Type} [Fintype G] [Fintype G'] [Fintype G'']

variable {𝒜} {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ} {gr'' : G'' → ℤ × ℤ}

variable (𝒜) in
/-- The free graded module on the generators of height `i`. -/
noncomputable def obj (gr : G → ℤ × ℤ) (i : ℤ) : GradedModuleCatB 𝒜 :=
  GradedModuleCatB.free 𝒜 fun x : {x : G // (gr x).1 = i} => (gr x.1).2

/-- The morphism from the generators of height `i` to those of height `j` given by a block of a
homogeneous matrix. -/
noncomputable def block {k : ℤ} {P : Matrix G G' K} (hP : IsHomogeneous 𝒜 gr gr' k P)
    (i j : ℤ) : obj 𝒜 gr i ⟶ obj 𝒜 gr' j :=
  GradedModuleCatB.ofLinearMap
    (Matrix.vecMulLinear (P.submatrix (Subtype.val : {x : G // (gr x).1 = i} → G)
      (Subtype.val : {y : G' // (gr' y).1 = j} → G')))
    fun _ _ hf => GradedModuleCatB.vecMul_mem_freeDeg 𝒜 _ _ (fun t t' => (hP t.1 t'.1).1) hf

/-- Equal matrices have equal blocks. -/
theorem block_congr {k l : ℤ} {P Q : Matrix G G' K} (hP : IsHomogeneous 𝒜 gr gr' k P)
    (hQ : IsHomogeneous 𝒜 gr gr' l Q) (h : P = Q) (i j : ℤ) :
    block hP i j = block hQ i j := by
  subst h
  rfl

/-- The blocks of a product are the composites of the blocks. -/
theorem block_comp {k l m : ℤ} {P : Matrix G G' K} {Q : Matrix G' G'' K}
    (hP : IsHomogeneous 𝒜 gr gr' k P) (hQ : IsHomogeneous 𝒜 gr' gr'' l Q)
    (hPQ : IsHomogeneous 𝒜 gr gr'' m (P * Q)) {i j n : ℤ} (hij : i + k = j) :
    block hP i j ≫ block hQ j n = block hPQ i n := by
  refine GradedModuleCatB.hom_ext_apply fun f => ?_
  refine (Matrix.vecMul_vecMul _ _ _).trans (congrArg (Matrix.vecMul f) ?_)
  ext x z
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Cancellation.sum_subtype_of_zero (fun y => (gr' y).1 = j)
    (fun y => P x.1 y * Q y z.1) fun y hy => by
      by_cases h0 : P x.1 y = 0
      · rw [h0, zero_mul]
      · exact absurd (((hP x.1 y).2 h0).trans (by rw [x.2, hij])) hy

/-- A block off the height of the matrix is zero. -/
theorem block_eq_zero {k : ℤ} {P : Matrix G G' K} (hP : IsHomogeneous 𝒜 gr gr' k P) {i j : ℤ}
    (hij : i + k ≠ j) : block hP i j = 0 := by
  refine GradedModuleCatB.hom_ext_apply fun f => ?_
  refine (congrArg (Matrix.vecMul f) ?_).trans (Matrix.vecMul_zero f)
  ext x y
  by_contra h0
  exact hij (by rw [← y.2, (hP x.1 y.1).2 h0, x.2])

/-- The blocks of the zero matrix are zero. -/
theorem block_zero {k : ℤ} {P : Matrix G G' K} (hP : IsHomogeneous 𝒜 gr gr' k P) (h : P = 0)
    (i j : ℤ) : block hP i j = 0 := by
  subst h
  exact GradedModuleCatB.hom_ext_apply fun f => Matrix.vecMul_zero f

/-- The blocks of a sum are the sums of the blocks. -/
theorem block_add {k l m : ℤ} {P Q : Matrix G G' K} (hP : IsHomogeneous 𝒜 gr gr' k P)
    (hQ : IsHomogeneous 𝒜 gr gr' l Q) (hPQ : IsHomogeneous 𝒜 gr gr' m (P + Q)) (i j : ℤ) :
    block hPQ i j = block hP i j + block hQ i j :=
  GradedModuleCatB.hom_ext_apply fun f =>
    Matrix.vecMul_add (P.submatrix (Subtype.val : {x : G // (gr x).1 = i} → G)
      (Subtype.val : {y : G' // (gr' y).1 = j} → G')) _ f

/-- The diagonal blocks of the identity matrix are identities. -/
theorem block_one [DecidableEq G] {k : ℤ} (h : IsHomogeneous 𝒜 gr gr k (1 : Matrix G G K))
    (i : ℤ) : block h i i = 𝟙 _ := by
  refine GradedModuleCatB.hom_ext_apply fun f => ?_
  refine (congrArg (Matrix.vecMul f) ?_).trans (Matrix.vecMul_one f)
  exact Matrix.submatrix_one _ Subtype.val_injective

variable (𝒜) in
/-- The cochain complex of free graded modules of a homogeneous matrix of height one with square
zero: in place `i` the free module on the generators of height `i`. -/
noncomputable def complex (gr : G → ℤ × ℤ) (M : Matrix G G K)
    (hM : IsHomogeneous 𝒜 gr gr 1 M) (hsq : M * M = 0) :
    CochainComplex (GradedModuleCatB 𝒜) ℤ where
  X := obj 𝒜 gr
  d := block hM
  shape i j hij := block_eq_zero hM hij
  d_comp_d' i j n hij _ := by
    rw [block_comp hM hM (hM.mul hM rfl) hij]
    exact block_zero _ hsq i n

variable {M : Matrix G G K} {hM : IsHomogeneous 𝒜 gr gr 1 M} {hsq : M * M = 0}
  {M' : Matrix G' G' K} {hM' : IsHomogeneous 𝒜 gr' gr' 1 M'} {hsq' : M' * M' = 0}

/-- The chain map of a homogeneous matrix of height zero commuting with the differentials. -/
noncomputable def chainMap {P : Matrix G G' K} (hP : IsHomogeneous 𝒜 gr gr' 0 P)
    (h : M * P = P * M') : complex 𝒜 gr M hM hsq ⟶ complex 𝒜 gr' M' hM' hsq' where
  f i := block hP i i
  comm' i j hij := by
    change block hP i i ≫ block hM' i j = block hM i j ≫ block hP j j
    rw [block_comp hP hM' (hP.mul hM' (zero_add 1)) (add_zero i),
      block_comp hM hP (hM.mul hP (add_zero 1)) hij]
    exact block_congr _ _ h.symm i j

/-- The homotopy of a homogeneous matrix of height `-1`. -/
noncomputable def homotopyOfMatrix [DecidableEq G] {P : Matrix G G' K} {Q : Matrix G' G K}
    (hP : IsHomogeneous 𝒜 gr gr' 0 P) (hPc : M * P = P * M')
    (hQ : IsHomogeneous 𝒜 gr' gr 0 Q) (hQc : M' * Q = Q * M) {H : Matrix G G K}
    (hH : IsHomogeneous 𝒜 gr gr (-1) H) (h : P * Q = 1 + (M * H + H * M)) :
    Homotopy (chainMap (hM := hM) (hsq := hsq) (hM' := hM') (hsq' := hsq') hP hPc ≫
        chainMap hQ hQc) (𝟙 (complex 𝒜 gr M hM hsq)) where
  hom i j := block hH i j
  zero i j hij := block_eq_zero hH fun h0 => hij (show j + 1 = i by omega)
  comm i := by
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    change block hP i i ≫ block hQ i i = block hM i (i + 1) ≫ block hH (i + 1) i +
      block hH i (i - 1) ≫ block hM (i - 1) i + 𝟙 (obj 𝒜 gr i)
    have hMH : IsHomogeneous 𝒜 gr gr 0 (M * H) := hM.mul hH (add_neg_cancel 1)
    have hHM : IsHomogeneous 𝒜 gr gr 0 (H * M) := hH.mul hM (neg_add_cancel 1)
    rw [block_comp hP hQ (hP.mul hQ (add_zero 0)) (add_zero i),
      block_comp hM hH hMH rfl, block_comp hH hM hHM (sub_eq_add_neg i 1).symm,
      ← block_one isHomogeneous_one i, ← block_add hMH hHM (hMH.add hHM),
      ← block_add (hMH.add hHM) isHomogeneous_one ((hMH.add hHM).add isHomogeneous_one)]
    exact block_congr _ _ (h.trans (add_comm _ _)) i i

/-- Homotopy equivalent based graded complexes give homotopy equivalent cochain complexes of
graded modules. -/
theorem IsHomotopyEquivalent.nonempty_homotopyEquiv [DecidableEq G] [DecidableEq G']
    (h : IsHomotopyEquivalent 𝒜 gr M gr' M') :
    Nonempty (HomotopyEquiv (complex 𝒜 gr M hM hsq) (complex 𝒜 gr' M' hM' hsq')) := by
  obtain ⟨P, Q, H, H', hP, hQ, hH, hH', h1, h2, h3, h4⟩ := h
  exact ⟨⟨chainMap hP h1, chainMap hQ h2, homotopyOfMatrix hP h1 hQ h2 hH h3,
    homotopyOfMatrix hQ h2 hP h1 hH' h4⟩⟩

end Complex

end GradedMatrix
