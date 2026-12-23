/-
Exceptional fibres of Seifert pieces as points of marked sets.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.MatchedRoots
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Vertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex

/-!
# Exceptional fibres as marks

Let groups `X` and `Y` act on marked sets with a common completion, and let the stabilisers of two
corresponding points `w` and `w'` be bordered Seifert groups.  If their exceptional elements are
points of the marked sets, from which an operation leads to `w` and to `w'`, then the cones of the
two groups are matched, and matched exceptional fibres are conjugate in the completion.

## Main definitions

* `UniversalPairing.MarksExceptional`: the exceptional elements are points of a marked set.

## Main results

* `UniversalPairing.marksExceptional_of_powerClass`: exceptional fibres of a fibre class.
* `UniversalPairing.IsMarkedCompletion.exists_equiv_roots`: the cones are matched.
-/

open Function MulAction NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y W' : Type} [Group X]
  [Group Y] [MulAction X W] [MulAction Y W'] {A : Marking O Q C X W} {B : Marking O Q C Y W'}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {m' : ∀ i, M i → W'}
  {j : Y →* permLimit X} {k : ι → permLimit X} {γ : ∀ k, W' → OrbitQuotient W (permKernel X k)}
  {ε ε' : Bool} {g g' q q' n n' : ℕ} {α : Fin q → ℕ} {α' : Fin q' → ℕ} {β : Fin q → ℤ}
  {β' : Fin q' → ℤ} {w : W} {w' : W'} {c : C} {o : O} {r : Q}

/-- **The exceptional elements** of the group of the point `w` are the points of colour `c` from
which the operation `o` leads to `w`, with their elements `r`. -/
structure MarksExceptional (A : Marking O Q C X W) (c : C) (o : O) (r : Q)
    (e : stabilizer X w ≃* BorderedGroup ε g n α β) : Prop where
  exists_point {u} : IsExceptional u → ∃ z, A.col z = c ∧ A.op o z = w ∧ A.val r z = e.symm u
  exists_element {z} : A.col z = c → A.op o z = w → ∃ u, IsExceptional u ∧ A.val r z = e.symm u
  eq_of_val_eq {z z'} : A.col z = c → A.col z' = c → A.op o z = w → A.op o z' = w →
    A.val r z = A.val r z' → z = z'

variable {e : stabilizer X w ≃* BorderedGroup ε g n α β}
  {e' : stabilizer Y w' ≃* BorderedGroup ε' g' n' α' β'}

/-- **The exceptional fibres of a fibre class.**  If all elements that keep the class of the fibre
of `w` fix `w`, then it is enough that the elements of `X` which generate their own centraliser and
have a power in common with the fibre are the points of colour `c` from which the operation `o`
leads to `w`. -/
theorem marksExceptional_of_powerClass (hL : LowDimensionalTopology.SeifertBordered.IsLarge ε g n α)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i))
    (hst : stabilizer X (PowerClass.mk (e.symm fibre : X)) ≤ stabilizer X w)
    (hpt : ∀ x : X, PowerClass.mk x = .mk (e.symm fibre : X) →
      Subgroup.centralizer {x} ≤ Subgroup.zpowers x →
        ∃ z, A.col z = c ∧ A.op o z = w ∧ A.val r z = x)
    (hel : ∀ z, A.col z = c → A.op o z = w → PowerClass.mk (A.val r z) = .mk (e.symm fibre : X) ∧
      Subgroup.centralizer {A.val r z} ≤ Subgroup.zpowers (A.val r z))
    (hinj : ∀ z z', A.col z = c → A.col z' = c → A.val r z = A.val r z' → z = z') :
    MarksExceptional A c o r e where
  exists_point {u} hu := by
    obtain ⟨hc, k, hk, m, hm⟩ := hu
    have hα : ∀ i, α i ≠ 0 := fun i => by have := hL.two_le i; omega
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h1 : u = 1 := eq_one_of_isOfFinOrder hL.bordered hα hco
        (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, by simpa using hm.symm⟩)
      obtain ⟨l, hl⟩ := hc (x := fibre) (by simp [h1, Subgroup.mem_centralizer_singleton_iff])
      have h2 := fibre_zpow_eq_one (ε := ε) (g := g) (n := n) (β := β) hα hL.bordered (q := 1) (by
        simpa [h1] using hl.symm)
      omega
    have h1 : PowerClass.mk (e.symm u : X) = .mk (e.symm fibre : X) :=
      PowerClass.mk_eq_mk.2 ⟨k, m, hk, hm0, by
        have := congrArg (fun y => (e.symm y : X)) hm
        simpa using this.symm⟩
    refine hpt _ h1 fun y hy => ?_
    rw [Subgroup.mem_centralizer_singleton_iff] at hy
    have h2 : y • w = w := hst (by
      rw [← h1, mem_stabilizer_iff, PowerClass.smul_mk, hy, mul_inv_cancel_right])
    obtain ⟨l, hl⟩ := hc (x := e ⟨y, h2⟩) (by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact e.symm.injective (Subtype.ext (by simpa using hy)))
    refine ⟨l, ?_⟩
    have := congrArg (fun y => (e.symm y : X)) hl
    simpa using this
  exists_element {z} hc hz := by
    obtain ⟨h1, h2⟩ := hel z hc hz
    have h3 : A.val r z • w = w := hst (h1 ▸ PowerClass.mem_stabilizer_self _)
    refine ⟨e ⟨A.val r z, h3⟩, ⟨fun y hy => ?_, ?_⟩, by simp⟩
    · rw [Subgroup.mem_centralizer_singleton_iff] at hy
      obtain ⟨l, hl⟩ := h2 (x := (e.symm y : X)) (by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have := congrArg (fun y => (e.symm y : X)) hy
        simpa using this)
      refine ⟨l, e.symm.injective (Subtype.ext ?_)⟩
      simpa using hl
    · obtain ⟨k, m, hk, -, h4⟩ := PowerClass.mk_eq_mk.1 h1
      refine ⟨k, hk, m, e.symm.injective (Subtype.ext ?_)⟩
      simpa using h4.symm
  eq_of_val_eq h1 h2 _ _ := hinj _ _ h1 h2

namespace IsMarkedCompletion

variable (h : IsMarkedCompletion A a m B b m' j k γ)
include h

/-- Elements that are conjugate by one of the elements that carry `w` to `w'` are conjugate by each
of them in all finite quotients, up to the stabiliser of `w'`. -/
theorem exists_conj_eq {p₀ p : permLimit X} (hp₀ : Corresponds γ w' w p₀)
    (hp : Corresponds γ w' w p) {u : X} {u' : Y} (hu : j u' = p * toPermLimit X u * p⁻¹) (l : ℕ) :
    ∃ y : stabilizer Y w', permProj X l (p₀ * toPermLimit X u * p₀⁻¹) =
      permProj X l (j (y * u' * (y : Y)⁻¹)) := by
  obtain ⟨y, hy, h1⟩ := h.mem_limitClosure hp hp₀ l
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [map_mul j, map_mul j, map_inv j, map_mul _ _ (j y)⁻¹, map_mul _ (j y), map_inv, h1, hu,
    ← map_inv, ← map_mul, ← map_mul]
  congr 1
  group

/-- **The cones of corresponding points are matched** when the exceptional elements are points of
the marked sets.  The element `p` carries `w` to `w'`, and the fibre to the fibre up to its
direction. -/
theorem exists_equiv_roots [Group.FG X] [Finite (orbitRel.Quotient X W)] [Group.ResiduallyFinite X]
    [Group.ResiduallyFinite Y] (hA : MarksExceptional A c o r e) (hB : MarksExceptional B c o r e')
    {p : permLimit X} (hp : Corresponds γ w' w p) {t : ℤˣ}
    (ht : j (e'.symm (fibre ^ (t : ℤ))) = p * toPermLimit X (e.symm fibre) * p⁻¹)
    (hL : LowDimensionalTopology.SeifertBordered.IsLarge ε g n α)
    (hL' : LowDimensionalTopology.SeifertBordered.IsLarge ε' g' n' α')
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (hco' : ∀ i, IsCoprime (α' i : ℤ) (β' i))
    {x : Fin q → BorderedGroup ε g n α β}
    {x' : Fin q' → BorderedGroup ε' g' n' α' β'} (hx : ∀ i, IsConeRoot i (x i))
    (hx' : ∀ i, IsConeRoot i (x' i)) :
    ∃ (τ : Fin q ≃ Fin q') (s : Fin q → ℤˣ), (∀ l, α' (τ l) = α l) ∧ ∀ k l, ∃ y,
      permProj X k (p * toPermLimit X (e.symm (x l)) * p⁻¹) =
        permProj X k (j (e'.symm (y * x' (τ l) ^ (s l : ℤ) * y⁻¹))) := by
  let i₀ : BorderedGroup ε g n α β →* permLimit X :=
    (toPermLimit X).comp ((stabilizer X w).subtype.comp e.symm.toMonoidHom)
  let j₀ : BorderedGroup ε' g' n' α' β' →* permLimit X :=
    j.comp ((stabilizer Y w').subtype.comp e'.symm.toMonoidHom)
  have hi : Injective i₀ := (isCompletionMap_toPermLimit.injective).comp
    (Subtype.val_injective.comp e.symm.injective)
  have hj : Injective j₀ := h.isCompletionMap.injective.comp
    (Subtype.val_injective.comp e'.symm.injective)
  have hfib : ∀ p₁ ∈ {p | Corresponds γ w' w p}, ∃ s : ℤˣ,
      j₀ (fibre ^ (s : ℤ)) = p₁ * i₀ fibre * p₁⁻¹ := fun p₁ hp₁ => by
    have hc : ∀ y ∈ stabilizer Y w', j y * j₀ fibre * (j y)⁻¹ = j₀ fibre ∨
        j y * j₀ fibre * (j y)⁻¹ = (j₀ fibre)⁻¹ := fun y hy => by
      have h1 := congrArg j₀ (conj_fibre_bordered (e' ⟨y, hy⟩))
      have h2 : j₀ (e' ⟨y, hy⟩) = j y := by simp [j₀]
      rw [map_mul, map_mul, map_inv, map_zpow, h2] at h1
      rcases Int.units_eq_one_or (sign (e' ⟨y, hy⟩)) with h3 | h3 <;> rw [h3] at h1
      exacts [.inl (by simpa using h1), .inr (by simpa using h1)]
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, p₁ * p⁻¹ * j₀ fibre * (p₁ * p⁻¹)⁻¹ = j₀ fibre ^ (s : ℤ) := by
      rcases conj_eq_or_of_mem_limitClosure (h.mem_limitClosure hp hp₁) hc with h1 | h1
      exacts [⟨1, by simpa using h1⟩, ⟨-1, by simpa using h1⟩]
    refine ⟨s * t, ?_⟩
    calc j₀ (fibre ^ ((s * t : ℤˣ) : ℤ)) = (j₀ fibre ^ (s : ℤ)) ^ (t : ℤ) := by
          rw [Units.val_mul, zpow_mul, map_zpow, map_zpow]
      _ = p₁ * p⁻¹ * j₀ (fibre ^ (t : ℤ)) * (p₁ * p⁻¹)⁻¹ := by rw [← hs, conj_zpow, map_zpow]
      _ = p₁ * i₀ fibre * p₁⁻¹ := by
          rw [show j₀ (fibre ^ (t : ℤ)) = p * i₀ fibre * p⁻¹ from ht]
          group
  suffices hτ : ∃ τ : Fin q ≃ Fin q', ∀ l, α' (τ l) = α l ∧ ∃ s : ℤˣ,
      ∃ p₁ ∈ {p | Corresponds γ w' w p}, j₀ (x' (τ l) ^ (s : ℤ)) = p₁ * i₀ (x l) * p₁⁻¹ by
    obtain ⟨τ, hτ⟩ := hτ
    choose s p₁ hp₁ hs using fun l => (hτ l).2
    refine ⟨τ, s, fun l => (hτ l).1, fun k l => ?_⟩
    obtain ⟨y, hy⟩ := h.exists_conj_eq hp (hp₁ l) (hs l) k
    exact ⟨e' y, hy.trans (by simp)⟩
  refine UniversalPairing.exists_equiv_roots (i := i₀) (j := j₀) hi hj hL hL' hco hco' hx
    hx' hfib (M := fun u u' => ∃ z z' p, Corresponds γ z' z p ∧ A.col z = c ∧ A.op o z = w ∧
      A.val r z = e.symm u ∧ B.col z' = c ∧ B.op o z' = w' ∧ B.val r z' = e'.symm u')
    ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u u' ⟨z, z', p, hp, -, hz, hu, -, hz', hu'⟩
    have h1 := h.corresponds_op hp o
    rw [hz, hz'] at h1
    refine ⟨p, h1, ?_⟩
    have h2 := h.map_val_eq hp r
    rwa [hu, hu'] at h2
  · rintro u u' ⟨z, z', p, hp, hc, hz, hu, hc', hz', hu'⟩ v v'
    refine ⟨(e.symm v : X) • z, (e'.symm v' : Y) • z', _, h.corresponds_smul hp _ _,
      (A.col_smul _ _).trans hc, ?_, ?_, (B.col_smul _ _).trans hc', ?_, ?_⟩
    · rw [A.op_smul, hz]
      exact (e.symm v).2
    · rw [A.val_smul, hu]
      simp
    · rw [B.op_smul, hz']
      exact (e'.symm v').2
    · rw [B.val_smul, hu']
      simp
  · intro u hu
    obtain ⟨z, hc, hz, hu⟩ := hA.exists_point hu
    obtain ⟨z', p', hp'⟩ := h.exists_corresponds_right z
    have h1 := h.corresponds_op hp' o
    rw [hz] at h1
    obtain ⟨y, hy⟩ := h.exists_smul_eq h1 hp
    have hc' : B.col (y • z') = c := ((B.col_smul _ _).trans (h.col_eq hp')).trans hc
    have hz' : B.op o (y • z') = w' := (B.op_smul _ _ _).trans hy
    obtain ⟨u', hu', h2⟩ := hB.exists_element hc' hz'
    have h3 := h.corresponds_smul hp' y 1
    rw [one_smul] at h3
    exact ⟨u', hu', z, y • z', _, h3, hc, hz, hu, hc', hz', h2⟩
  · intro u' hu'
    obtain ⟨z', hc', hz', hu'⟩ := hB.exists_point hu'
    obtain ⟨z, p', hp'⟩ := h.exists_corresponds z'
    have h1 := h.corresponds_op hp' o
    rw [hz'] at h1
    obtain ⟨y, hy⟩ := h1.exists_smul_eq hp
    have hc : A.col (y • z) = c := ((A.col_smul _ _).trans (h.col_eq hp').symm).trans hc'
    have hz : A.op o (y • z) = w := (A.op_smul _ _ _).trans hy
    obtain ⟨u, hu, h2⟩ := hA.exists_element hc hz
    have h3 := h.corresponds_smul hp' 1 y
    rw [one_smul] at h3
    exact ⟨u, hu, y • z, z', _, h3, hc, hz, h2, hc', hz', hu'⟩
  · rintro u v u' ⟨z, z', p, hp, hc, hz, hu, hc', hz', hu'⟩
      ⟨z₁, z₁', p₁, hp₁, hc₁, hz₁, hu₁, hc₁', hz₁', hu₁'⟩
    obtain rfl := hB.eq_of_val_eq hc' hc₁' hz' hz₁' (hu'.trans hu₁'.symm)
    obtain ⟨y, rfl⟩ := hp.exists_smul_eq hp₁
    have hy : y • w = w := by rw [← hz, ← A.op_smul, hz₁, hz]
    refine ⟨e ⟨y, hy⟩, e.symm.injective (Subtype.ext ?_)⟩
    rw [← hu₁, A.val_smul, hu]
    simp
  · rintro u u' v' ⟨z, z', p, hp, hc, hz, hu, hc', hz', hu'⟩
      ⟨z₁, z₁', p₁, hp₁, hc₁, hz₁, hu₁, hc₁', hz₁', hu₁'⟩
    obtain rfl := hA.eq_of_val_eq hc hc₁ hz hz₁ (hu.trans hu₁.symm)
    obtain ⟨y, rfl⟩ := h.exists_smul_eq hp hp₁
    have hy : y • w' = w' := by rw [← hz', ← B.op_smul, hz₁', hz']
    refine ⟨e' ⟨y, hy⟩, e'.symm.injective (Subtype.ext ?_)⟩
    rw [← hu₁', B.val_smul, hu']
    simp

end IsMarkedCompletion

end UniversalPairing
