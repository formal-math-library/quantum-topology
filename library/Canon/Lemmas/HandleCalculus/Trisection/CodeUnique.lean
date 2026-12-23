/-
A trisection diagram has only one datum up to the numbering of its crossings.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Canon.Trisection.Diagram
import Mathlib.Data.List.Sort

/-!
# The datum of a diagram is unique

Two data of one trisection diagram differ only in the numbering of the crossings, so they have
the same contractions.

## Main results

* `HandleCalculus.contraction_eq_of_isCode`.
* `HandleCalculus.bracket_eq_of_isCode`.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

section Lists

variable {g : ℕ} {X X' : Type*}

/-- Lists sorted by angle that correspond member by member, keeping the angles, correspond as
lists. -/
theorem eq_map_of_angles {L : Fin g → List X} {L' : Fin g → List X'} {p : X → ℝ} {p' : X' → ℝ}
    (hs : ∀ i, (L i).Pairwise fun x y => p x < p y)
    (hs' : ∀ i, (L' i).Pairwise fun x y => p' x < p' y)
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten)
    (hL' : (List.ofFn L').flatten.Nodup) (e : X ≃ X')
    (he : ∀ i x, x ∈ L i → e x ∈ L' i ∧ p' (e x) = p x) (i : Fin g) :
    L' i = (L i).map e := by
  have hperm : (L' i).Perm ((L i).map e) := by
    rw [List.perm_ext_iff_of_nodup (nodup_of_nodup_flatten hL' i)
      ((nodup_of_nodup_flatten hL.1 i).map e.injective)]
    intro z
    rw [List.mem_map]
    refine ⟨fun hz => ⟨e.symm z, ?_, e.apply_symm_apply z⟩, ?_⟩
    · obtain ⟨l, hl, hzl⟩ := List.mem_flatten.1 (hL.2 (e.symm z))
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
      have hzj := (he j _ hzl).1
      rw [e.apply_symm_apply] at hzj
      by_contra hi
      exact notMem_of_nodup_flatten hL' (i := i) (i' := j) (fun h => hi (h ▸ hzl)) hz hzj
    · rintro ⟨x, hx, rfl⟩
      exact (he i x hx).1
  refine hperm.eq_of_pairwise (le := fun a b => p' a < p' b)
    (fun _ _ _ _ h h' => absurd h' h.not_gt) (hs' i) ?_
  rw [List.pairwise_map]
  exact (hs i).imp_of_mem fun ha hb h => by rwa [(he i _ ha).2, (he i _ hb).2]

/-- A crossing in a sorted list is determined by its angle. -/
theorem eq_of_mem_of_angle_eq {L : List X} {p : X → ℝ} (hs : L.Pairwise fun x y => p x < p y)
    {x y : X} (hx : x ∈ L) (hy : y ∈ L) (h : p x = p y) : x = y := by
  by_contra hne
  induction hs with
  | nil => simp at hx
  | cons hd hs ih =>
    rcases List.mem_cons.1 hx with h₁ | h₁ <;> rcases List.mem_cons.1 hy with h₂ | h₂
    · exact hne (h₁.trans h₂.symm)
    · exact (hd _ h₂).ne (h₁ ▸ h)
    · exact (hd _ h₁).ne (h₂ ▸ h.symm)
    · exact ih h₁ h₂

end Lists

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The sign of a crossing is determined by the curves and the angles. -/
theorem sign_unique {o : Manifold.Orientation (𝓡 2) S} {a b : Circle → S} {s t : ℝ} {ε ε' : ℤˣ}
    (h : Trisection.IsCrossing o a b s t ε) (h' : Trisection.IsCrossing o a b s t ε') : ε' = ε := by
  by_contra hne
  obtain rfl : ε' = -ε := Int.units_ne_iff_eq_neg.1 hne
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)), e.orientation = o.toFun (a (Circle.exp s)) := by
    let f := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm
    have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨(finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm 0⟩
    exact ⟨f.adjustToOrientation _, f.orientation_adjustToOrientation _⟩
  have p := h.2 e he
  have p' := h'.2 e he
  simp only [Units.val_neg, Int.cast_neg, neg_mul, neg_pos] at p'
  linarith

/-- Two lists of the crossings of a pair of systems correspond, keeping curves, angles and
signs. -/
theorem exists_crossing_equiv {o : Manifold.Orientation (𝓡 2) S} {g n n' : ℕ}
    {X X' Y Y' : Type*} {a b : Fin g → Circle → S} {La : Fin g → List X} {La' : Fin g → List X'}
    {Lb : Fin g → List Y} {Lb' : Fin g → List Y'} {ιa : Fin n → X} {ιa' : Fin n' → X'}
    {ιb : Fin n → Y} {ιb' : Fin n' → Y'} {pa : X → ℝ} {pa' : X' → ℝ} {pb : Y → ℝ}
    {pb' : Y' → ℝ} {ε : Fin n → ℤˣ} {ε' : Fin n' → ℤˣ}
    (h : Trisection.IsPairCode o a b La Lb ιa ιb pa pb ε)
    (h' : Trisection.IsPairCode o a b La' Lb' ιa' ιb' pa' pb' ε')
    (hι : Function.Injective ιa) (hι' : Function.Injective ιa')
    (hpa : ∀ x, pa x ∈ Ico 0 (2 * π)) (hpb : ∀ y, pb y ∈ Ico 0 (2 * π))
    (hpa' : ∀ x, pa' x ∈ Ico 0 (2 * π)) (hpb' : ∀ y, pb' y ∈ Ico 0 (2 * π))
    (hs : ∀ i, (La i).Pairwise fun x y => pa x < pa y)
    (hs' : ∀ i, (La' i).Pairwise fun x y => pa' x < pa' y)
    (ha : (List.ofFn La).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn La).flatten)
    (hb : (List.ofFn Lb).flatten.Nodup ∧ ∀ y, y ∈ (List.ofFn Lb).flatten)
    (ha' : (List.ofFn La').flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn La').flatten)
    (hb' : (List.ofFn Lb').flatten.Nodup ∧ ∀ y, y ∈ (List.ofFn Lb').flatten) :
    ∃ e : Fin n ≃ Fin n', ∀ x,
      (∀ i, ιa x ∈ La i → ιa' (e x) ∈ La' i ∧ pa' (ιa' (e x)) = pa (ιa x)) ∧
      (∀ j, ιb x ∈ Lb j → ιb' (e x) ∈ Lb' j ∧ pb' (ιb' (e x)) = pb (ιb x)) ∧
      ε' (e x) = ε x := by
  have key : ∀ x, ∃ i j y, ιa x ∈ La i ∧ ιb x ∈ Lb j ∧ ιa' y ∈ La' i ∧ ιb' y ∈ Lb' j ∧
      pa' (ιa' y) = pa (ιa x) ∧ pb' (ιb' y) = pb (ιb x) ∧ ε' y = ε x := fun x => by
    obtain ⟨_, hl, hxi⟩ := List.mem_flatten.1 (ha.2 (ιa x))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨_, hl, hxj⟩ := List.mem_flatten.1 (hb.2 (ιb x))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    have hc := h.1 i j x hxi hxj
    obtain ⟨y, hyi, hyj, hyp, hyq⟩ := h'.2 i j _ (hpa _) _ (hpb _) hc.1
    have hc' := h'.1 i j y hyi hyj
    rw [hyp, hyq] at hc'
    exact ⟨i, j, y, hxi, hxj, hyi, hyj, hyp, hyq, sign_unique hc hc'⟩
  choose fi fj f h1 h2 h3 h4 h5 h6 h7 using key
  have hinj : Function.Injective f := fun x x' hxx => by
    have hi : fi x = fi x' := by
      by_contra hne
      exact notMem_of_nodup_flatten ha'.1 hne (h3 x') (hxx ▸ h3 x)
    refine hι (eq_of_mem_of_angle_eq (hs (fi x')) (hi ▸ h1 x) (h1 x') ?_)
    rw [← h5 x, ← h5 x', hxx]
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨_, hl, hyi⟩ := List.mem_flatten.1 (ha'.2 (ιa' y))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨_, hl, hyj⟩ := List.mem_flatten.1 (hb'.2 (ιb' y))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨x, hxi, hxj, hxp, hxq⟩ :=
      h.2 i j _ (hpa' _) _ (hpb' _) (h'.1 i j y hyi hyj).1
    refine ⟨x, hι' (eq_of_mem_of_angle_eq (hs' i) ?_ hyi ((h5 x).trans hxp))⟩
    have hi : fi x = i := by
      by_contra hne
      exact notMem_of_nodup_flatten ha.1 hne hxi (h1 x)
    exact hi ▸ h3 x
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ⟨fun i hi => ?_, fun j hj => ?_, h7 x⟩⟩
  · obtain rfl : fi x = i := by
      by_contra hne
      exact notMem_of_nodup_flatten ha.1 hne hi (h1 x)
    exact ⟨h3 x, h5 x⟩
  · obtain rfl : fj x = j := by
      by_contra hne
      exact notMem_of_nodup_flatten hb.1 hne hj (h2 x)
    exact ⟨h4 x, h6 x⟩

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C]

/-- Two data of one diagram have the same contraction. -/
theorem contraction_eq_of_isCode {T : Trisection.Diagram} {D D' : Trisection.Code T.genus}
    (h : Trisection.IsCode T D) (h' : Trisection.IsCode T D') (P : A →ₗ[k] B →ₗ[k] k)
    (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) :
    D'.stateSum P Q R ΛA ΛB ΛC = D.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨pA, pB, pC, rA, rB, rC, sA, sB, sC, hab, hbc, hca⟩ := h
  obtain ⟨qA, qB, qC, rA', rB', rC', sA', sB', sC', hab', hbc', hca'⟩ := h'
  obtain ⟨e₁, he₁⟩ := exists_crossing_equiv hab hab' Sum.inl_injective Sum.inl_injective rA rB
    rA' rB' sA sA' D.curveA_once D.curveB_once D'.curveA_once D'.curveB_once
  obtain ⟨e₂, he₂⟩ := exists_crossing_equiv hbc hbc' Sum.inr_injective Sum.inr_injective rB rC
    rB' rC' sB sB' D.curveB_once D.curveC_once D'.curveB_once D'.curveC_once
  obtain ⟨e₃, he₃⟩ := exists_crossing_equiv hca hca' Sum.inr_injective Sum.inr_injective rC rA
    rC' rA' sC sC' D.curveC_once D.curveA_once D'.curveC_once D'.curveA_once
  rw [← TripleCode.value_ofCode, ← TripleCode.value_ofCode]
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC (TripleCode.ofCode D) (TripleCode.ofCode D')
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) e₁ e₂ e₃ ?_ ?_ ?_
    (fun x => (he₁ x).2.2) (fun x => (he₂ x).2.2) (fun x => (he₃ x).2.2)
  · refine eq_map_of_angles sA sA' D.curveA_once D'.curveA_once.1 (e₁.sumCongr e₃) fun i x hx => ?_
    rcases x with x | x
    exacts [(he₁ x).1 i hx, (he₃ x).2.1 i hx]
  · refine eq_map_of_angles sB sB' D.curveB_once D'.curveB_once.1 (e₁.sumCongr e₂) fun i x hx => ?_
    rcases x with x | x
    exacts [(he₁ x).2.1 i hx, (he₂ x).1 i hx]
  · refine eq_map_of_angles sC sC' D.curveC_once D'.curveC_once.1 (e₂.sumCongr e₃) fun i x hx => ?_
    rcases x with x | x
    exacts [(he₂ x).2.1 i hx, (he₃ x).1 i hx]

/-- Two data of one diagram have the same bracket. -/
theorem bracket_eq_of_isCode {T : Trisection.Diagram} {D D' : Trisection.Code T.genus}
    (h : Trisection.IsCode T D) (h' : Trisection.IsCode T D') (P : A →ₗ[k] B →ₗ[k] k)
    (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) :
    D'.bracket P Q R = D.bracket P Q R :=
  contraction_eq_of_isCode h h' P Q R _ _ _

end HandleCalculus

end
