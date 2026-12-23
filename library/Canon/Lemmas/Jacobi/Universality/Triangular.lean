/-
Invariants of finite type from a universal one.
-/
import Canon.Jacobi.OneTermPart
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.Forest.ChordPeel
import Canon.Lemmas.Jacobi.Forest.SelfChords
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.Vassiliev.Universal
import Canon.Vassiliev.Symbol

/-!
# Invariants of finite type from a universal one

An unframed weight system is a functional on closed Jacobi diagrams modulo the one-term relation.
So if the parts of degree `n` of a series modulo that relation are invariants of order at most `n`
with the classes of the chord diagrams as symbols, every invariant of order at most `n` is a
linear function of the parts of degree at most `n`.

## Main results

* `Jacobi.exists_functional_of_unframedWeightSystem`
* `Jacobi.exists_functionals_of_isSymbol`
* `Jacobi.exists_linearMap_of_isSymbol`
* `Jacobi.exists_componentMaps_of_isSymbol`
-/

open Knot ChordDiagram Vassiliev
open scoped Manifold

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

omit [Invertible (2 : k)] in
/-- The chord on one circle is the class of the chord diagram with one chord. -/
theorem of_strandChord_circle :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ()) =
      ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide))) := by
  rw [ofChordSpace_of_mk]
  refine TangleSpace.of_iso (Iso.of_pair (Equiv.equivOfIsEmpty (Fin 0) Empty) (Equiv.refl (Fin 2))
    (fun x => ?_) fun _ => SiteKind.SameLegs.of_eq _ ?_)
  · rcases x with ⟨v, i⟩ | l
    · exact Fin.elim0 v
    · fin_cases l <;> rfl
  · rfl

/-- A diagram with an isolated chord comes from unframed chord diagrams equal to zero. -/
theorem toReduced_eq_zero_of_hasIsolatedChord {D : TangleDiagram Unit} (hD : D.HasIsolatedChord)
    {x : ChordDiagram.Space k 1}
    (hx : ofChordSpace k x = TangleSpace.of k (fun _ : Unit => SiteKind.circle) D) :
    ChordDiagram.Space.toReduced k 1 x = 0 := by
  obtain ⟨p, q, l, hpq, hrot⟩ := hD
  set D' := D.setLegs () (p :: q :: l)
  have hlegs : D'.legs () = p :: q :: l := setLegs_legs_self D hrot.perm.symm
  have hiso : Iso (fun _ : Unit => SiteKind.circle) D D' :=
    Iso.of_pair (Equiv.refl D.V) (Equiv.refl D.L)
      (fun x => by
        show D.graph.pair (halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) x) =
          halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) (D.graph.pair x)
        rw [halfEdgeEquiv_refl]
        rfl)
      fun _ => by
        show (D'.legs ()).IsRotated ((D.legs ()).map (Equiv.refl D.L))
        rw [hlegs, Equiv.coe_refl]
        erw [List.map_id]
        exact hrot.symm
  have hpeel : TangleSpace.of k (fun _ : Unit => SiteKind.interval) (strandChord () ()) *
      TangleSpace.of k _ (D'.removeChord hpq) =
        TangleSpace.of k (fun _ : Unit => SiteKind.interval) D' :=
    (of_mul_of_eq_of_stack k _ _).trans
      (TangleSpace.of_iso (iso_stack_strandChord_removeChord_of_legs D' hpq hlegs)).symm
  obtain ⟨y, hy⟩ := (ofChordSpace_bijective k).2
    (lineClosure k (TangleSpace.of k _ (D'.removeChord hpq)))
  have hxy : x = ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide)) * y := by
    refine ofChordSpace_injective k ?_
    rw [hx, ofChordSpace_mul, hy, ← of_strandChord_circle, ← TangleSpace.of_iso hiso,
      ← lineClosure_of k (strandChord () ()), ← lineClosure_mul, hpeel, lineClosure_of]
  rw [hxy, ChordDiagram.Space.toReduced_mul, ChordDiagram.Space.toReduced_theta, zero_mul]

/-- An unframed weight system is a functional on diagrams modulo the one-term relation. -/
theorem exists_functional_of_unframedWeightSystem (n : ℕ) (w : unframedWeightSystem k n) :
    ∃ φ : ClosedSpace.FIQuotient k n →ₗ[k] k, ∀ D, φ (oneTermChordClass k n D) = w.1 D := by
  set e := LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)
  set Λ₀ : ReducedSpace k 1 →ₗ[k] k := Submodule.liftQ (fourTerm k 1 ⊔ oneTerm k 1)
    (Finsupp.linearCombination k (extendByZero k n w.1)) (fourTerm_sup_oneTerm_le_ker k n w)
  set Λ : ChordDiagram.Space k 1 →ₗ[k] k := Λ₀.comp (ChordDiagram.Space.toReduced k 1)
  set ψ := (Λ.comp e.symm.toLinearMap).domRestrict
    (degreePart k (fun _ : Unit => SiteKind.circle) n)
  have hker : ClosedSpace.isolatedChordSpan k n ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 ?_
    rintro a ⟨D, -, hD, ha⟩
    show Λ₀ (ChordDiagram.Space.toReduced k 1 (e.symm a)) = 0
    rw [toReduced_eq_zero_of_hasIsolatedChord k hD ((e.apply_symm_apply _).trans ha)]
    exact map_zero _
  refine ⟨Submodule.liftQ _ ψ hker, fun D => ?_⟩
  show Λ₀ (ChordDiagram.Space.toReduced k 1 (e.symm (e (ChordDiagram.Space.of k D.1)))) = w.1 D
  rw [e.symm_apply_apply, ChordDiagram.Space.toReduced_of]
  change Finsupp.linearCombination k (extendByZero k n w.1) (Finsupp.single D.1 1) = w.1 D
  rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos D.2]

variable {k}

variable {P : (m : ℕ) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
  ClosedSpace.FIQuotient k m}

/-- **Every invariant of finite type is a function of a universal one.** -/
theorem exists_functionals_of_isSymbol (hV : ∀ m, Link.IsVassilievOfOrderLE m (P m))
    (hS : ∀ m, IsSymbol m (P m) (oneTermChordClass k m)) (d : ℕ) :
    ∀ u ∈ invariantsOfOrderLE k 1 d, ∃ φ : (m : ℕ) → ClosedSpace.FIQuotient k m →ₗ[k] k,
      IsSymbol d u (fun D => φ d (oneTermChordClass k d D)) ∧
        ∀ K, u K = ∑ m ∈ Finset.range (d + 1), φ m (P m K) := by
  induction d with
  | zero =>
    intro u hu
    obtain ⟨f, hf⟩ := exists_functional_of_unframedWeightSystem k 0
      ⟨braidSymbol 0 (braidVal u), braidSymbol_mem_unframedWeightSystem hu⟩
    have hsu : IsSymbol 0 u (fun D => f (oneTermChordClass k 0 D)) := by
      simpa only [hf] using isSymbol_braidSymbol hu
    set u' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → k :=
      fun K => f (P 0 K)
    have h2 : Link.IsVassilievOfOrderLE 0 (u - u') :=
      (invariantsOfOrderLE k 1 0).sub_mem hu (isVassilievOfOrderLE_map (hV 0) f.toAddMonoidHom)
    have h3 : IsSymbol 0 (u - u') 0 := by
      have h : IsSymbol 0 u' (fun D => f (oneTermChordClass k 0 D)) :=
        isSymbol_map (hS 0) f.toAddMonoidHom
      simpa only [sub_self] using isSymbol_sub hsu h
    have h4 : u = u' := sub_eq_zero.1 (eq_zero_of_braidSymbol_eq_zero h2
      (isSymbol_unique (isSymbol_braidSymbol h2) h3))
    refine ⟨Function.update 0 0 f, by simpa using hsu, fun K => ?_⟩
    simp [congrFun h4 K, u']
  | succ d ih =>
    intro u hu
    obtain ⟨f, hf⟩ := exists_functional_of_unframedWeightSystem k (d + 1)
      ⟨braidSymbol (d + 1) (braidVal u), braidSymbol_mem_unframedWeightSystem hu⟩
    have hsu : IsSymbol (d + 1) u (fun D => f (oneTermChordClass k (d + 1) D)) := by
      simpa only [hf] using isSymbol_braidSymbol hu
    set u' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → k :=
      fun K => f (P (d + 1) K)
    have h2 : Link.IsVassilievOfOrderLE (d + 1) (u - u') :=
      (invariantsOfOrderLE k 1 (d + 1)).sub_mem hu
        (isVassilievOfOrderLE_map (hV (d + 1)) f.toAddMonoidHom)
    have h3 : IsSymbol (d + 1) (u - u') 0 := by
      have h : IsSymbol (d + 1) u' (fun D => f (oneTermChordClass k (d + 1) D)) :=
        isSymbol_map (hS (d + 1)) f.toAddMonoidHom
      simpa only [sub_self] using isSymbol_sub hsu h
    obtain ⟨φ, -, hφ⟩ := ih _ (isVassilievOfOrderLE_of_braidSymbol_eq_zero h2
      (isSymbol_unique (isSymbol_braidSymbol h2) h3))
    refine ⟨Function.update φ (d + 1) f, by simpa using hsu, fun K => ?_⟩
    rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun m hm => by
      rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.1 hm))], ← hφ K]
    exact (sub_add_cancel (u K) (u' K)).symm

/-- Universality on the product of the quotients, with the symbol on the top degree. -/
theorem exists_linearMap_of_isSymbol (hV : ∀ m, Link.IsVassilievOfOrderLE m (P m))
    (hS : ∀ m, IsSymbol m (P m) (oneTermChordClass k m)) (n : ℕ) :
    ∀ v ∈ invariantsOfOrderLE k 1 n, ∃ W : ((m : ℕ) → ClosedSpace.FIQuotient k m) →ₗ[k] k,
      (∀ z, (∀ m ≤ n, z m = 0) → W z = 0) ∧
      IsSymbol n v (fun D => W (Pi.single n (oneTermChordClass k n D))) ∧
      ∀ K, v K = W fun m => P m K := by
  intro v hv
  obtain ⟨φ, hsym, hval⟩ := exists_functionals_of_isSymbol hV hS n v hv
  refine ⟨∑ m ∈ Finset.range (n + 1), (φ m).comp (LinearMap.proj m), fun z hz => ?_, ?_,
    fun K => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun m hm => by
      simp [hz m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
  · convert hsym using 2 with D
    rw [LinearMap.sum_apply, Finset.sum_eq_single n (fun m _ hm => by simp [hm]) (by simp)]
    simp
  · simpa using hval K

variable {Z : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
  GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle)}

/-- The image modulo the one-term relation of a part of order at most `n` has order at most
`n`. -/
theorem isVassilievOfOrderLE_oneTermPart {n : ℕ}
    (h : Link.IsVassilievOfOrderLE n fun K =>
      GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
        (Z K)) :
    Link.IsVassilievOfOrderLE n fun K => oneTermPart ℝ n (Z K) := by
  refine ⟨fun L L' hL => congrArg (ClosedSpace.FIQuotient.mk ℝ n) (Subtype.ext (h.1 L L' hL)),
    fun j K T hj hT => ?_⟩
  have h0 := h.2 j K T hj hT
  simp only [← map_zsmul, ← map_sum] at h0 ⊢
  refine (congrArg (ClosedSpace.FIQuotient.mk ℝ n) (Subtype.ext ?_)).trans (map_zero _)
  exact h0

/-- Universality in terms of the parts of the series themselves. -/
theorem exists_componentMaps_of_isSymbol
    (hV : ∀ m, Link.IsVassilievOfOrderLE m fun K => oneTermPart ℝ m (Z K))
    (hS : ∀ m, IsSymbol m (fun K => oneTermPart ℝ m (Z K)) (oneTermChordClass ℝ m)) (n : ℕ) :
    ∀ v ∈ invariantsOfOrderLE ℝ 1 n, ∃ w : ℕ → ClosedSpace ℝ →ₗ[ℝ] ℝ, ∀ K,
      v K = ∑ m ∈ Finset.range (n + 1), w m
        (GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) m
          (Z K)) := by
  intro v hv
  obtain ⟨φ, -, hval⟩ := exists_functionals_of_isSymbol hV hS n v hv
  choose w hw using fun m => LinearMap.exists_extend
    ((φ m).comp (ClosedSpace.FIQuotient.mk ℝ m))
  refine ⟨w, fun K => (hval K).trans (Finset.sum_congr rfl fun m _ => ?_)⟩
  exact (LinearMap.congr_fun (hw m) ⟨_, (Z K).2 m⟩).symm

end Jacobi
