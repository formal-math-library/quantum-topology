/-
The sign of a problem with pieces as a function of one of them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledLists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlacedSections

/-!
# The sign as a function of one piece

The sign of a problem with pieces put in at its punctures changes like a sign when one of the pieces
is changed.

## Main results

* `KnotContact.DiscProblem.isSignRule_filled`: the rules of signs for one piece.
-/

open Filter List Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Bornology (cobounded)

namespace EndProblem

/-- A pair added to a problem that is written with lists. -/
theorem ofLists_addPair (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
    (l : List (ℂ → Vec)) (L : List ((ℂ → Vec) → ℝ)) (η : Fin 2 → ℂ → Vec)
    (q : Fin 2 → (ℂ → Vec) → ℝ) : (ofLists F B l L).addPair η q = ofLists F B
      (l ++ ofFn fun j => dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (η j)) (L ++ ofFn q) := by
  rw [← ofFn_get l, ← ofFn_get L, ← ofFn_fin_append, ← ofFn_fin_append, ofLists_ofFn,
    ofLists_ofFn, addPair]

theorem movedImages_addPair (A : EndProblem) (η : Fin 2 → ℂ → Vec) (q : Fin 2 → (ℂ → Vec) → ℝ)
    (x ε : ℝ) : (A.addPair η q).movedImages x ε = A.movedImages x ε ++ ofFn fun j z =>
      (ε ^ 2)⁻¹ • dbarOperator (Fin.elim0 : Fin 0 → ℝ) A.potential (η j)
        (insertedCoord x ε z) := by
  rw [movedImages, movedImages, ← ofFn_fin_append]
  refine congrArg ofFn (funext fun k => ?_)
  induction k using Fin.addCases <;> simp [addPair]

theorem movedForms_addPair (A : EndProblem) (η : Fin 2 → ℂ → Vec) (q : Fin 2 → (ℂ → Vec) → ℝ)
    (x ε : ℝ) : (A.addPair η q).movedForms x ε = A.movedForms x ε ++ ofFn fun j ξ =>
      q j fun ζ => ξ (insertedPoint x ε ζ) := by
  rw [movedForms, movedForms, ← ofFn_fin_append]
  refine congrArg ofFn (funext fun k => ?_)
  induction k using Fin.addCases <;> simp [addPair]

end EndProblem

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {s : EndProblem → ℤˣ}
  {Z : Fin P.arity → EndProblem} {ε : ℝ}

/-- Reversing an equation of a piece reverses the sign. -/
theorem filled_neg (hs : IsSignRule top P.radial s) (i : Fin P.arity) (A : EndProblem)
    (j : Fin A.equations)
    (h : (P.filled top Q (Function.update Z i A) ε).IsComparable top P.radial) :
    s (P.filled top Q (Function.update Z i
      { A with form := Function.update A.form j fun ξ => -A.form j ξ }) ε) =
      -s (P.filled top Q (Function.update Z i A) ε) := by
  obtain ⟨l, l', L, L', hl⟩ :=
    exists_filled_update (top := top) (Q := Q) (Function.update Z i A) i ε
  simp only [Function.update_self, Function.update_idem] at hl
  have h1 := hl A rfl rfl
  set F := (P.filled top Q (Function.update Z i A) ε).frame
  set B := (P.filled top Q (Function.update Z i A) ε).potential
  let A' : EndProblem := { A with form := Function.update A.form j fun ξ => -A.form j ξ }
  change s (P.filled top Q (Function.update Z i A') ε) = _
  rw [hl A' rfl rfl]
  let M := A.movedForms (P.puncture i) ε
  let q (ξ : ℂ → Vec) : ℝ := A.form j fun ζ => ξ (insertedPoint (P.puncture i) ε ζ)
  have hM : M.length = A.equations := length_ofFn
  have h2 : A'.movedForms (P.puncture i) ε = M.set j fun ξ => -q ξ := by
    refine Eq.trans (congrArg ofFn (funext₂ fun k ξ => ?_)) (ofFn_update
      (fun k (ξ : ℂ → Vec) => A.form k fun ζ => ξ (insertedPoint (P.puncture i) ε ζ)) j _)
    by_cases hk : k = j
    · simp [A', q, hk]
    · simp [A', hk]
  have h3 : L ++ A'.movedForms (P.puncture i) ε ++ L' =
      (L ++ M ++ L').set (L.length + j) fun ξ => -q ξ := by
    rw [h2, set_append_left _ _ (by simp [hM]), set_append_right _ _ (by simp),
      Nat.add_sub_cancel_left]
  have h4 : L.length + (j : ℕ) < (L ++ M ++ L').length := by
    simp only [length_append, hM]
    omega
  have h5 : (L ++ M ++ L').get ⟨L.length + j, h4⟩ = q := by
    rw [get_eq_getElem, getElem_append_left (by simp [hM]), getElem_append_right (by simp)]
    simp [M, q, EndProblem.movedForms]
  rw [h3, EndProblem.ofLists_set _ _ ⟨L.length + j, h4⟩, ← h5]
  exact (hs.neg _ ⟨L.length + j, h4⟩ (h1 ▸ h)).trans (by rw [h1]; rfl)

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A dual pair added to a piece** does not change the sign at small scales. -/
theorem eventually_filled_addPair (R : EndRealisation top P.radial W E)
    (htop : top.IsFramed P.radial) (hs : IsSignRule top P.radial s)
    (hsR : ∀ (A : EndProblem) (σ : ℤˣ), A.IsComparable top P.radial →
      A.HasSign top P.radial σ → s A = σ)
    (hx : Function.Injective P.puncture) (hQ : ∀ a, Q a ∈ discForms P.puncture)
    (hZ : ∀ k l, (Z k).form l ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.filled top Q Z ε).IsComparable top P.radial)
    (i : Fin P.arity) {r : Vec} {η : Fin 2 → ℂ → Vec} {q : Fin 2 → (ℂ → Vec) → ℝ}
    (hη : ∀ j, η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (Z i).frame r)
    (hfar : ∃ ρ : ℝ, ∀ j, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → η j z = 0)
    (hq : ∀ i, q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) (h0 : ∀ a j, (Z i).form a (η j) = 0)
    (h1 : ∀ a j, q a (η j) = if a = j then 1 else 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      s (P.filled top Q (Function.update Z i ((Z i).addPair η q)) ε) = s (P.filled top Q Z ε) := by
  obtain ⟨ρ, hρ⟩ := hfar
  have hη' (j) : η j =ᶠ[cobounded ℂ] 0 := by
    refine hasBasis_cobounded_norm.eventually_iff.2 ⟨ρ, trivial, fun z hz => ?_⟩
    by_cases hz' : z ∈ upperHalf
    · exact hρ j z hz' hz
    · exact (hη j).1 z fun h => hz' h.1
  filter_upwards [hR, self_mem_nhdsWithin,
    eventually_all.2 fun j => eventually_comp_insertedCoord_mem (top := top) (Q := Q) hx i (hη j)
      (hη' j) P.radial,
    eventually_all.2 fun j => eventually_form_comp_insertedCoord_eq_zero (top := top) hx hQ hZ i
      (hη' j) fun a => h0 a j] with ε hR hε h2 h3
  set x := P.puncture i
  set A := P.filled top Q Z ε with hA
  let g (j : Fin 2) : ℂ → Vec := η j ∘ insertedCoord x ε
  let p (a : Fin 2) (ξ : ℂ → Vec) : ℝ := q a fun ζ => ξ (insertedPoint x ε ζ)
  have hp (a) : p a ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := by
    obtain ⟨N, z, l, hz, h⟩ := mem_discForms_iff.1 (hq a)
    exact mem_discForms_iff.2 ⟨N, fun k => insertedPoint x ε (z k), l,
      fun k => insertedPoint_mem (hz k), fun ξ => h _⟩
  have hg : ∃ ρ : ℝ, ∀ j, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → g j z = 0 := by
    obtain ⟨ρ, -, h⟩ := hasBasis_cobounded_norm.eventually_iff.1 (eventually_all.2 fun j =>
      (comp_insertedCoord_mem_localMaps (hη' j) x hε).2)
    exact ⟨ρ, fun j z _ hz => h hz j⟩
  have hpg (a j) : p a (g j) = if a = j then 1 else 0 := by
    simp only [p, g, Function.comp_apply, insertedCoord_insertedPoint _ hε, h1]
  have h4 := hs.addPair A g p hR (fun j => (h2 j).1) hg hp (fun a j => h3 j a) hpg
  obtain ⟨l, l', L, L', hl⟩ := exists_filled_update (top := top) (Q := Q) Z i ε
  have h5 := hl (Z i) rfl rfl
  rw [Function.update_eq_self, ← hA] at h5
  have h6 := (congrArg (fun A => A.addPair g p) h5).trans (EndProblem.ofLists_addPair _ _ _ _ _ _)
  have h7 := hR.addPair R (fun j => (h2 j).1) hg hp (fun a j => h3 j a) hpg
  obtain ⟨σ, hσ, -⟩ := h7.existsUnique_hasSign R htop
  rw [← h4, hsR _ σ h7 hσ, hl ((Z i).addPair η q) rfl rfl, EndProblem.movedImages_addPair,
    EndProblem.movedForms_addPair, ← append_assoc, ← append_assoc]
  rw [h6] at h7 hσ
  have h8 : (ofFn fun j z => (ε ^ 2)⁻¹ • dbarOperator (Fin.elim0 : Fin 0 → ℝ) (Z i).potential (η j)
      (insertedCoord x ε z)) =
        ofFn fun j => dbarOperator (Fin.elim0 : Fin 0 → ℝ) A.potential (g j) :=
    congrArg ofFn (funext fun j => (h2 j).2.symm)
  rw [h8]
  exact hsR _ σ (h7.append_swap R (by simp) (by simp)).1
    (hσ.append_swap R htop h7 (by simp) (by simp))

/-- **The sign at small scales as a function of one piece** satisfies the rules of signs. -/
theorem isSignRule_filled (R : EndRealisation top P.radial W E) (hs : IsSignRule top P.radial s)
    (hsR : ∀ (A : EndProblem) (σ : ℤˣ), A.IsComparable top P.radial →
      A.HasSign top P.radial σ → s A = σ) (hP : P.HasIndex k)
    (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C)
    (hQ : P.IsFramedBy Q) (hn : n + ∑ i, (C i).index = P.unknowns + top.index)
    (hZ : ∀ i, (Z i).IsComparable (C i) (r i)) (i : Fin P.arity) :
    IsSignRule (C i) (r i) fun A => limUnder (𝓝[>] (0 : ℝ)) fun ε =>
      s (P.filled top Q (Function.update Z i A) ε) := by
  have hZ' {A : EndProblem} (hA : A.IsComparable (C i) (r i)) (j) :
      (Function.update Z i A j).IsComparable (C j) (r j) := by
    obtain rfl | hj := eq_or_ne j i
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hZ j
  have key {A : EndProblem} (hA : A.IsComparable (C i) (r i)) :=
    exists_filled_eq hs hP htop hC hends hQ hn (hZ' hA)
  refine ⟨fun Y hY => ?_, fun A j hA => ?_, fun A η q hA hη hfar hq h0 h1 => ?_⟩
  · obtain ⟨σ, hσ⟩ := key (hY 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨σ', hσ'⟩ := key (hY 1 ⟨zero_le_one, le_rfl⟩)
    let Y' : ∀ j, EndFamily (C j) := Function.update (fun j => .const (Z j) (hZ j).isOver
      (hZ j).isFramed.1 (hZ j).image_far (hZ j).isFramed.2.1) i Y
    have h1 (t : ℝ) : (fun j => (Y' j).at t) = Function.update Z i (Y.at t) :=
      funext fun j => Function.apply_update (fun _ (Y : EndFamily _) => Y.at t) _ i Y j
    rw [limUnder_eq_of_eventually (hσ.mono fun _ h => h.2),
      limUnder_eq_of_eventually (hσ'.mono fun _ h => h.2)]
    refine filled_eq_of_family hs hP htop hC hends hQ hn Y' (convex_Icc 0 1)
      (fun j t ht => congrFun (h1 t) j ▸ hZ' (hY t ht) j) (t := 0) (t' := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ?_ ?_
    · exact (h1 0).symm ▸ hσ.mono fun _ h => h.2
    · exact (h1 1).symm ▸ hσ'.mono fun _ h => h.2
  · obtain ⟨σ, hσ⟩ := key hA
    rw [limUnder_eq_of_eventually (hσ.mono fun _ h => h.2)]
    exact limUnder_eq_of_eventually (hσ.mono fun ε h => (filled_neg hs i A j h.1).trans
      (congrArg _ h.2))
  · obtain ⟨σ, hσ⟩ := key hA
    have hx : Function.Injective P.puncture := by
      obtain ⟨-, -, Φ, T, m, hg, -⟩ := hP
      exact hg.injective_puncture
    have h2 := eventually_filled_addPair R htop.isFramed hs hsR hx hQ.2.1
      (fun j => (hZ' hA j).isFramed.2.1) (hσ.mono fun _ h => h.1) i (r := r i) (η := η) (q := q)
    rw [Function.update_self] at h2
    simp only [Function.update_idem] at h2
    rw [limUnder_eq_of_eventually (hσ.mono fun _ h => h.2)]
    exact limUnder_eq_of_eventually (hσ.mp ((h2 hη hfar hq h0 h1).mono fun ε h h' =>
      h.trans h'.2))

end DiscProblem

end KnotContact

end
