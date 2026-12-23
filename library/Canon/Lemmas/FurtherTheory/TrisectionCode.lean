/-
Every trisection diagram has a trisection datum.
-/
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Trisection.Diagram

/-!
# Data of trisection diagrams

Curves of two colours are transverse on a compact square of angles, so they cross finitely often.
The crossings of each curve, listed by increasing angle, with the signs of their frames, form a
datum of the diagram.

## Main results

* `FurtherTheory.finite_crossingSet`: a pair of colours has finitely many crossings.
* `FurtherTheory.exists_isCode`: every diagram has a datum.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open Trisection Manifold

variable (T : Diagram)

/-- The crossings of the colours `a` and `b`: two numbers of curves and two angles in
`[0, 2π)`. -/
def crossingSet (a b : Fin 3) : Set ((Fin T.genus × Fin T.genus) × (ℝ × ℝ)) :=
  {q | q.2.1 ∈ Ico 0 (2 * π) ∧ q.2.2 ∈ Ico 0 (2 * π) ∧
    T.curve a q.1.1 (Circle.exp q.2.1) = T.curve b q.1.2 (Circle.exp q.2.2)}

/-- The velocity of a curve of a diagram vanishes nowhere. -/
theorem velocity_ne_zero (c : Fin 3) (i : Fin T.genus) (s : ℝ) :
    velocity (T.curve c i) s ≠ 0 := by
  have hs := T.isSmoothEmbedding c i
  have hd : MDifferentiableAt (𝓡 1) (𝓡 2) (T.curve c i) (Circle.exp s) :=
    hs.contMDiff.mdifferentiableAt (by simp)
  have hv : velocity (T.curve c i) s =
      mfderiv (𝓡 1) (𝓡 2) (T.curve c i) (Circle.exp s) (circleExpVelocity s) :=
    DFunLike.congr_fun
      (hd.hasMFDerivAt.comp s (mdifferentiableAt_circleExp s).hasMFDerivAt).mfderiv (1 : ℝ)
  rw [hv]
  exact fun h => circleExpVelocity_ne_zero s
    ((hs.isImmersion.isImmersionAt _).mfderiv_injective (by simp)
      (h.trans (map_zero _).symm))

/-- Two colours cross finitely often. -/
theorem finite_crossingSet {a b : Fin 3} (hab : a ≠ b) : (crossingSet T a b).Finite := by
  have hfin : ∀ i j, {q : ℝ × ℝ | q.1 ∈ Icc 0 (2 * π) ∧ q.2 ∈ Icc 0 (2 * π) ∧
      T.curve a i (Circle.exp q.1) = T.curve b j (Circle.exp q.2) ∧
      ¬ (False ∧ ∃ k : ℤ, q.1 - q.2 = k * 0)}.Finite := fun i j =>
    Manifold.finite_crossings_pair (I := 𝓡 2) (γ := fun θ => T.curve a i (Circle.exp θ))
      (δ := fun θ => T.curve b j (Circle.exp θ)) False
      (((T.isSmoothEmbedding a i).contMDiff.comp
        contMDiff_circleExp).of_le (by simp))
      (((T.isSmoothEmbedding b j).contMDiff.comp
        contMDiff_circleExp).of_le (by simp))
      False.elim
      (fun t h => velocity_ne_zero T a i t (DFunLike.congr_fun h (1 : ℝ)))
      (fun s t h _ => T.transverse a b hab i j s t h) 0 (2 * π)
  refine ((finite_iUnion fun p : Fin T.genus × Fin T.genus =>
    (hfin p.1 p.2).image fun q => (p, q))).subset ?_
  rintro ⟨p, q⟩ ⟨hs, ht, h⟩
  exact mem_iUnion.2 ⟨p, q, ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ht, h, fun h => h.1⟩, rfl⟩

/-- Curves of one colour that share a point are equal, and so are the angles. -/
theorem eq_of_curve_eq {c : Fin 3} {i i' : Fin T.genus} {s s' : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (hs' : s' ∈ Ico 0 (2 * π))
    (h : T.curve c i (Circle.exp s) = T.curve c i' (Circle.exp s')) : i = i' ∧ s = s' := by
  obtain ⟨e, H₁, H₂, he, -, hd⟩ := T.isTrisectionDiagram c
  obtain rfl : i = i' := by
    by_contra hne
    exact disjoint_left.1 (hd.lower_disjoint hne) (mem_range_self (f := e ∘ T.curve c i) _)
      ⟨Circle.exp s', (congrArg e h).symm⟩
  exact ⟨rfl, Circle.exp_injOn_Ico (by simp) hs hs'
    ((T.isSmoothEmbedding c i).isEmbedding.injective h)⟩

/-- Transverse curves of an oriented surface cross with a sign. -/
theorem exists_isCrossing {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {a b : Circle → S} {s t : ℝ}
    (h : a (Circle.exp s) = b (Circle.exp t))
    (hl : LinearIndependent ℝ ![velocity a s, velocity b t]) :
    ∃ ε, IsCrossing o a b s t ε := by
  by_cases hpos : ∀ e : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)), e.orientation = o.toFun (a (Circle.exp s)) →
      0 < e.det fun i => ![velocity a s, velocity b t] (finCongr finrank_euclideanSpace_fin i)
  · exact ⟨1, h, fun e he => by simpa using hpos e he⟩
  push Not at hpos
  obtain ⟨e, he, hle⟩ := hpos
  refine ⟨-1, h, fun e' he' => ?_⟩
  have hli := hl.comp _ (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).injective
  have hne : e.det (fun i => ![velocity a s, velocity b t]
      (finCongr finrank_euclideanSpace_fin i)) ≠ 0 :=
    ((e.is_basis_iff_det).1 ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hd : 0 < e'.det e := (Module.Basis.orientation_eq_iff_det_pos e' e).1 (he'.trans he.symm)
  rw [e'.det.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_mul, one_mul, neg_pos]
  exact mul_neg_of_pos_of_neg hd (hle.lt_of_ne hne)

/-- A finite set whose members carry a curve number and an angle, different members different
ones, can be listed by increasing angle, curve by curve. -/
theorem exists_lists {X : Type*} [Fintype X] {g : ℕ} (f : X → Fin g) (p : X → ℝ)
    (hfp : ∀ x y, f x = f y → p x = p y → x = y) :
    ∃ L : Fin g → List X, (∀ i x, x ∈ L i ↔ f x = i) ∧
      (∀ i, (L i).Pairwise fun x y => p x < p y) ∧
      ((List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) := by
  classical
  refine ⟨fun i => ((Finset.univ.filter fun x => f x = i).toList).mergeSort
    fun x y => decide (p x ≤ p y), fun i x => by simp, fun i => ?_, ?_, fun x => ?_⟩
  · have hle := List.pairwise_mergeSort (le := fun x y : X => decide (p x ≤ p y))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by simp [le_total]) (Finset.univ.filter fun x => f x = i).toList
    have hnd := (List.mergeSort_perm (Finset.univ.filter fun x => f x = i).toList
      fun x y => decide (p x ≤ p y)).nodup_iff.2 (Finset.nodup_toList _)
    refine (hle.and hnd).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter] at hx hy
    exact lt_of_le_of_ne (by simpa using hxy.1) fun he => hxy.2 (hfp x y (hx.2.trans hy.2.symm) he)
  · refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij x hi hj => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
    · simp only [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter] at hi hj
      exact hij.ne (hi.2.symm.trans hj.2)
  · exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨f x, rfl⟩, by simp⟩

variable {T}

/-- Numbered crossings of two colours, in the lists by curve and angle, form their pair code. -/
theorem isPairCode_of_crossingSet {a b : Fin 3} {n : ℕ} (e : Fin n ≃ crossingSet T a b)
    {X Y : Type*} {La : Fin T.genus → List X} {Lb : Fin T.genus → List Y} {ιa : Fin n → X}
    {ιb : Fin n → Y} {pa : X → ℝ} {pb : Y → ℝ} {ε : Fin n → ℤˣ}
    (hLa : ∀ i x, ιa x ∈ La i ↔ (e x).1.1.1 = i) (hLb : ∀ i x, ιb x ∈ Lb i ↔ (e x).1.1.2 = i)
    (hpa : ∀ x, pa (ιa x) = (e x).1.2.1) (hpb : ∀ x, pb (ιb x) = (e x).1.2.2)
    (hε : ∀ x, IsCrossing T.surface.orientation (T.curve a (e x).1.1.1) (T.curve b (e x).1.1.2)
      (e x).1.2.1 (e x).1.2.2 (ε x)) :
    IsPairCode T.surface.orientation (T.curve a) (T.curve b) La Lb ιa ιb pa pb ε := by
  refine ⟨fun i j x hi hj => ?_, fun i j s hs t ht h => ⟨e.symm ⟨((i, j), (s, t)), hs, ht, h⟩, ?_⟩⟩
  · rw [← (hLa i x).1 hi, ← (hLb j x).1 hj, hpa, hpb]
    exact hε x
  · simp [hLa, hLb, hpa, hpb]

variable (T)

/-- Every trisection diagram has a datum. -/
theorem exists_isCode : ∃ D, IsCode T D := by
  have h01 := (finite_crossingSet T (a := 0) (b := 1) (by decide)).to_subtype
  have h12 := (finite_crossingSet T (a := 1) (b := 2) (by decide)).to_subtype
  have h20 := (finite_crossingSet T (a := 2) (b := 0) (by decide)).to_subtype
  let eAB := (Finite.equivFin (crossingSet T 0 1)).symm
  let eBC := (Finite.equivFin (crossingSet T 1 2)).symm
  let eCA := (Finite.equivFin (crossingSet T 2 0)).symm
  have sign : ∀ (a b : Fin 3), a ≠ b → ∀ q : crossingSet T a b, ∃ ε,
      IsCrossing T.surface.orientation
      (T.curve a q.1.1.1) (T.curve b q.1.1.2) q.1.2.1 q.1.2.2 ε := fun a b hab q =>
    exists_isCrossing _ q.2.2.2 (T.transverse a b hab _ _ _ _ q.2.2.2)
  choose σ hσ using sign
  have triple : ∀ {i j l : Fin T.genus} {u v w : Circle}, T.curve 0 i u = T.curve 1 j v →
      T.curve 0 i u = T.curve 2 l w → False := fun {i j l u v w} h h' =>
    disjoint_left.1 (T.noTriple i j l) ⟨mem_range_self u, v, h.symm⟩
      ⟨w, h'.symm⟩
  let fA := Sum.elim (fun x => (eAB x).1.1.1) fun z => (eCA z).1.1.2
  let pA := Sum.elim (fun x => (eAB x).1.2.1) fun z => (eCA z).1.2.2
  let fB := Sum.elim (fun x => (eAB x).1.1.2) fun y => (eBC y).1.1.1
  let pB := Sum.elim (fun x => (eAB x).1.2.2) fun y => (eBC y).1.2.1
  let fC := Sum.elim (fun y => (eBC y).1.1.2) fun z => (eCA z).1.1.1
  let pC := Sum.elim (fun y => (eBC y).1.2.2) fun z => (eCA z).1.2.1
  have inj₁ : ∀ {a b : Fin 3} (q q' : crossingSet T a b), q.1.1.1 = q'.1.1.1 →
      q.1.2.1 = q'.1.2.1 → q = q' := by
    rintro a b ⟨⟨⟨i, j⟩, s, t⟩, hs, ht, h⟩ ⟨⟨⟨i', j'⟩, s', t'⟩, hs', ht', h'⟩ hi hst
    dsimp only at hi hst h h'
    subst hi hst
    obtain ⟨rfl, rfl⟩ := eq_of_curve_eq T ht ht' (h.symm.trans h')
    rfl
  have inj₂ : ∀ {a b : Fin 3} (q q' : crossingSet T a b), q.1.1.2 = q'.1.1.2 →
      q.1.2.2 = q'.1.2.2 → q = q' := by
    rintro a b ⟨⟨⟨i, j⟩, s, t⟩, hs, ht, h⟩ ⟨⟨⟨i', j'⟩, s', t'⟩, hs', ht', h'⟩ hj hst
    dsimp only at hj hst h h'
    subst hj hst
    obtain ⟨rfl, rfl⟩ := eq_of_curve_eq T hs hs' (h.trans h'.symm)
    rfl
  have hA : ∀ x y, fA x = fA y → pA x = pA y → x = y := by
    have key : ∀ x z, fA (.inl x) = fA (.inr z) → pA (.inl x) = pA (.inr z) → False :=
      fun x z h h' => by
        simp only [fA, pA, Sum.elim_inl, Sum.elim_inr] at h h'
        refine triple (eAB x).2.2.2 (l := (eCA z).1.1.1) (w := Circle.exp (eCA z).1.2.1) ?_
        rw [h, h']
        exact (eCA z).2.2.2.symm
    rintro (x | x) (y | y) h h'
    · exact congrArg _ (eAB.injective (inj₁ _ _ h h'))
    · exact (key x y h h').elim
    · exact (key y x h.symm h'.symm).elim
    · exact congrArg _ (eCA.injective (inj₂ _ _ h h'))
  have hB : ∀ x y, fB x = fB y → pB x = pB y → x = y := by
    have key : ∀ x z, fB (.inl x) = fB (.inr z) → pB (.inl x) = pB (.inr z) → False :=
      fun x z h h' => by
        simp only [fB, pB, Sum.elim_inl, Sum.elim_inr] at h h'
        refine triple (eAB x).2.2.2 (l := (eBC z).1.1.2) (w := Circle.exp (eBC z).1.2.2) ?_
        rw [(eAB x).2.2.2, h, h']
        exact (eBC z).2.2.2
    rintro (x | x) (y | y) h h'
    · exact congrArg _ (eAB.injective (inj₂ _ _ h h'))
    · exact (key x y h h').elim
    · exact (key y x h.symm h'.symm).elim
    · exact congrArg _ (eBC.injective (inj₁ _ _ h h'))
  have hC : ∀ x y, fC x = fC y → pC x = pC y → x = y := by
    have key : ∀ x z, fC (.inl x) = fC (.inr z) → pC (.inl x) = pC (.inr z) → False :=
      fun x z h h' => by
        simp only [fC, pC, Sum.elim_inl, Sum.elim_inr] at h h'
        have e := (eBC x).2.2.2
        rw [h, h', (eCA z).2.2.2] at e
        exact triple e.symm (eCA z).2.2.2.symm
    rintro (x | x) (y | y) h h'
    · exact congrArg _ (eBC.injective (inj₂ _ _ h h'))
    · exact (key x y h h').elim
    · exact (key y x h.symm h'.symm).elim
    · exact congrArg _ (eCA.injective (inj₁ _ _ h h'))
  obtain ⟨LA, memA, sA, oA⟩ := exists_lists fA pA hA
  obtain ⟨LB, memB, sB, oB⟩ := exists_lists fB pB hB
  obtain ⟨LC, memC, sC, oC⟩ := exists_lists fC pC hC
  exact ⟨⟨_, _, _, LA, LB, LC, fun x => σ 0 1 (by decide) (eAB x),
      fun y => σ 1 2 (by decide) (eBC y), fun z => σ 2 0 (by decide) (eCA z), oA, oB, oC⟩,
    pA, pB, pC, Sum.forall.2 ⟨fun x => (eAB x).2.1, fun z => (eCA z).2.2.1⟩,
    Sum.forall.2 ⟨fun x => (eAB x).2.2.1, fun y => (eBC y).2.1⟩,
    Sum.forall.2 ⟨fun y => (eBC y).2.2.1, fun z => (eCA z).2.1⟩, sA, sB, sC,
    isPairCode_of_crossingSet eAB (fun i x => memA i _) (fun i x => memB i _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => hσ _ _ _ _),
    isPairCode_of_crossingSet eBC (fun i x => memB i _) (fun i x => memC i _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => hσ _ _ _ _),
    isPairCode_of_crossingSet eCA (fun i x => memC i _) (fun i x => memA i _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => hσ _ _ _ _)⟩

end FurtherTheory

end
