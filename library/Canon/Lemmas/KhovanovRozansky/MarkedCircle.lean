/-
The complex of a circle without crossings that carries one mark.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.Lemmas.Tangle.LinkCode

/-!
# The complex of a circle with one mark

A circle without crossings that carries one mark `x` is cut by its mark into one arc from `x` to
`x`, so its complex is the factorization `L^x_x` of that arc, placed in cohomological degree `0`.
Regarded over the rational numbers this factorization has the cohomology of `A⟨1⟩`, the
factorization of the circle without marks: the mark can be removed.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization

namespace GradedFactorization

/-- A factorization over the polynomial ring in one variable `x` with two basis elements, whose
differential takes the first to `c xᵏ` times the second, with `c ≠ 0`, and the second to zero,
regarded over the rational numbers: its cohomology is finite-dimensional in every parity and
degree and has the basis `xⁱ` times the second basis element, for `i < k`.  The variable is the
one element of any type with one element, and the rational numbers are the polynomial ring over
any empty type. -/
theorem finite_and_finrank_cohomology_restrict_of_two {ι κ : Type} [Unique ι] [IsEmpty κ] {n : ℕ}
    (f : κ → ι) (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
    (T : GradedFactorization ι n (MvPolynomial.rename f w)) (g₀ g₁ : T.Gen) (hne : g₀ ≠ g₁)
    (hall : ∀ g, g = g₀ ∨ g = g₁) (c : ℚ) (hc : c ≠ 0) (k : ℕ)
    (h0 : T.d (T.basis g₀)
      = (MvPolynomial.C c * MvPolynomial.X (default : ι) ^ k : MvPolynomial ι ℚ) • T.basis g₁)
    (h1 : T.d (T.basis g₁) = 0) (ε : ZMod 2) (j : ℤ) :
    Module.Finite ℚ ((T.restrict f hf).cohomology ε j) ∧
    Module.finrank ℚ ((T.restrict f hf).cohomology ε j)
      = if T.parity g₁ = ε ∧ ∃ i : ℕ, i < k ∧ j = T.deg g₁ + 2 * i then 1 else 0 := by
  classical
  let u : {i : ι // i ∉ Set.range f} := ⟨default, fun ⟨e, _⟩ => isEmptyElim e⟩
  have hu : ∀ m : {i : ι // i ∉ Set.range f} →₀ ℕ, m = Finsupp.single u (m u) := by
    intro m
    ext v
    have hv : v = u := Subtype.ext (Subsingleton.elim _ _)
    rw [hv, Finsupp.single_eq_same]
  let A : Set (T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ)) := {x | x.1 = g₀}
  let φ : T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ) →
      T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ) :=
    fun x => (g₁, x.2 + Finsupp.single u k)
  have hφ : Set.InjOn φ A := by
    rintro ⟨g, m⟩ hx ⟨g', m'⟩ hy hxy
    have e1 : g = g' := (show g = g₀ from hx).trans (show g' = g₀ from hy).symm
    have e2 : m + Finsupp.single u k = m' + Finsupp.single u k := congrArg Prod.snd hxy
    rw [e1, add_right_cancel e2]
  have hA : ∀ x ∈ A, (T.restrict f hf).dBar (Finsupp.single x 1)
      = Finsupp.single (φ x) c := by
    rintro ⟨g, m⟩ hx
    have hg : g = g₀ := hx
    subst hg
    refine Finsupp.ext ?_
    rintro ⟨g', m'⟩
    refine (dBar_restrict_single f hf T g g' m m').trans ?_
    show _ = (Finsupp.single ((g₁, m + Finsupp.single u k) :
      T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ)) c :
      T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ) →₀ ℚ) (g', m')
    rw [h0, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Finsupp.single_apply]
    rw [hu m, hu m']
    by_cases hg' : g₁ = g'
    · subst hg'
      simp only [mul_one, if_true, Finsupp.single_le_single, ← Finsupp.single_tsub,
        Finsupp.mapDomain_single, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
        ← Finsupp.single_add, Prod.mk.injEq, true_and]
      generalize m u = e
      generalize m' u = e'
      have hv : (u : ι) = default := rfl
      simp only [(Finsupp.single_injective u).eq_iff, hv,
        (Finsupp.single_injective (default : ι)).eq_iff]
      split_ifs with h1 h2 h3 h3 h3
      all_goals first | rfl | omega | simp
    · simp [hg']
  have hB : ∀ x ∉ A, (T.restrict f hf).dBar (Finsupp.single x 1) = 0 := by
    rintro ⟨g, m⟩ hx
    have hg : g = g₁ := (hall g).resolve_left hx
    subst hg
    refine Finsupp.ext ?_
    rintro ⟨g', m'⟩
    refine (dBar_restrict_single f hf T g g' m m').trans ?_
    rw [h1]
    simp only [map_zero, Finsupp.zero_apply, MvPolynomial.coeff_zero, ite_self]
    rfl
  have hdeg : ∀ m : {i : ι // i ∉ Set.range f} →₀ ℕ, Finsupp.degree m = m u := by
    intro m
    conv_lhs => rw [hu m]
    exact Finsupp.degree_single u (m u)
  have huniq : ∀ x y : T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ),
      (x ∉ A ∧ x ∉ φ '' A ∧ T.parity x.1 = ε
        ∧ T.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j) →
      (y ∉ A ∧ y ∉ φ '' A ∧ T.parity y.1 = ε
        ∧ T.deg y.1 + 2 * ((Finsupp.degree y.2 : ℕ) : ℤ) = j) → x = y := by
    rintro ⟨g, m⟩ ⟨g', m'⟩ ⟨hxA, -, -, hd⟩ ⟨hyA, -, -, hd'⟩
    have hg : g = g₁ := (hall g).resolve_left hxA
    have hg' : g' = g₁ := (hall g').resolve_left hyA
    subst hg
    subst hg'
    rw [hdeg] at hd hd'
    have h4 : m u = m' u := by
      have : ((m u : ℕ) : ℤ) = m' u := by linarith
      exact_mod_cast this
    rw [hu m, hu m', h4]
  have hsub : Subsingleton {x : T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ) //
      x ∉ A ∧ x ∉ φ '' A ∧ T.parity x.1 = ε
        ∧ T.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} :=
    ⟨fun x y => Subtype.ext (huniq _ _ x.2 y.2)⟩
  obtain ⟨e⟩ : Nonempty ((T.restrict f hf).cohomology ε j ≃ₗ[ℚ]
      ({x : T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ) // x ∉ A ∧ x ∉ φ '' A ∧ T.parity x.1 = ε
        ∧ T.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} →₀ ℚ)) :=
    ⟨cohomologyEquivOfMatching hφ (fun _ _ => hc) hA hB ε j⟩
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [finrank_cohomology_of_matching hφ (fun _ _ => hc) hA hB ε j]
  show Nat.card {x : T.Gen × ({i : ι // i ∉ Set.range f} →₀ ℕ) //
    x ∉ A ∧ x ∉ φ '' A ∧ T.parity x.1 = ε ∧ T.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} = _
  rw [natCard_subtype_eq_ite _ huniq]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨⟨g, m⟩, hxA, hxφ, hp, hd⟩
    have hg : g = g₁ := (hall g).resolve_left hxA
    subst hg
    refine ⟨hp, m u, ?_, ?_⟩
    · by_contra hk
      refine hxφ ⟨(g₀, Finsupp.single u (m u - k)), rfl, ?_⟩
      show (g, Finsupp.single u (m u - k) + Finsupp.single u k) = (g, m)
      rw [← Finsupp.single_add, Nat.sub_add_cancel (not_lt.1 hk), ← hu m]
    · rw [← hd, hdeg]
  · rintro ⟨hp, i, hik, hj⟩
    refine ⟨(g₁, Finsupp.single u i), fun h => hne h.symm, ?_, hp, ?_⟩
    · rintro ⟨⟨g, m⟩, -, hy⟩
      have h2 : m + Finsupp.single u k = Finsupp.single u i := congrArg Prod.snd hy
      have h3 := DFunLike.congr_fun h2 u
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at h3
      omega
    · rw [hdeg, Finsupp.single_eq_same, hj]

end GradedFactorization

end MatrixFactorization

namespace KhovanovRozansky

/-- The factorization `L^x_x` of an arc whose two ends are one mark `x`, over the polynomial ring
in `x` alone and regarded over the rational numbers: its cohomology is finite-dimensional, of
dimension one in odd parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and zero
elsewhere. -/
theorem finite_and_finrank_cohomology_restrict_arcFactorization_self {ι κ : Type} [Unique ι]
    [IsEmpty κ] (f : κ → ι) (hf : Function.Injective f) (n : ℕ) {w : MvPolynomial κ ℚ} (x : ι)
    (h : (MvPolynomial.X x ^ (n + 1) - MvPolynomial.X x ^ (n + 1) : MvPolynomial ι ℚ)
      = MvPolynomial.rename f w) (ε : ZMod 2) (j : ℤ) :
    Module.Finite ℚ ((((arcFactorizationB n x x).ofEq h).restrict f hf).cohomology ε j) ∧
    Module.finrank ℚ ((((arcFactorizationB n x x).ofEq h).restrict f hf).cohomology ε j)
      = if ε = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  have hx : x = default := Subsingleton.elim _ _
  subst hx
  have hsum : arcPoly n (MvPolynomial.X default : MvPolynomial ι ℚ) (MvPolynomial.X default)
      = MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X default ^ n := by
    unfold arcPoly
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  have h0 : ((arcFactorizationB n default default).ofEq h).d
      (((arcFactorizationB n default default).ofEq h).basis (0 : Fin 2))
      = (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X (default : ι) ^ n : MvPolynomial ι ℚ)
        • ((arcFactorizationB n default default).ofEq h).basis (1 : Fin 2) := by
    rw [← hsum]
    show Matrix.toLin' !![0, (MvPolynomial.X default - MvPolynomial.X default : MvPolynomial ι ℚ);
        arcPoly n (MvPolynomial.X default) (MvPolynomial.X default), 0]
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0)
      = arcPoly n (MvPolynomial.X default : MvPolynomial ι ℚ) (MvPolynomial.X default)
        • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have h1 : ((arcFactorizationB n default default).ofEq h).d
      (((arcFactorizationB n default default).ofEq h).basis (1 : Fin 2)) = 0 := by
    show Matrix.toLin' !![0, (MvPolynomial.X default - MvPolynomial.X default : MvPolynomial ι ℚ);
        arcPoly n (MvPolynomial.X default) (MvPolynomial.X default), 0]
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1) = 0
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have hc : (n : ℚ) + 1 ≠ 0 := by positivity
  have key := GradedFactorization.finite_and_finrank_cohomology_restrict_of_two f hf
    ((arcFactorizationB n default default).ofEq h) (0 : Fin 2) (1 : Fin 2) hne hall
    ((n : ℚ) + 1) hc n h0 h1 ε j
  refine ⟨key.1, key.2.trans ?_⟩
  have hp : ((arcFactorizationB n (default : ι) default).ofEq h).parity (1 : Fin 2) = 1 := rfl
  have hd : ((arcFactorizationB n (default : ι) default).ofEq h).deg (1 : Fin 2)
      = n + 1 - 2 * n := rfl
  rw [hp, hd]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, i, hi, h2⟩
    exact ⟨h1.symm, i, hi, by rw [h2]; ring⟩
  · rintro ⟨h1, i, hi, h2⟩
    exact ⟨h1.symm, i, hi, by rw [h2]; ring⟩

/-- A complex of graded factorizations whose only tensor factor is the factorization `L^x_x` of
an arc from the one mark `x` to itself, there being no end points: the resulting complex of
graded rational vector spaces has homology of dimension one in cohomological degree `0`, odd
parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and none elsewhere. -/
theorem finite_and_finrank_homology_of_eq_singleton_arc {ι κ : Type} [Unique ι] [IsEmpty κ]
    (f : κ → ι) (hf : Function.Injective f) {n : ℕ} {w : MvPolynomial κ ℚ} (x : ι)
    (l : List (complex.Piece ι n))
    (hl : l = [complex.Piece.ofFactorization (arcFactorizationB n x x)])
    (h : (complex.Piece.tensorList l).1 = MvPolynomial.rename f w) (e : ZMod 2) (j : ℤ)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (complex.Piece.tensorList l).2)))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  subst hl
  have h' : (MvPolynomial.X x ^ (n + 1) - MvPolynomial.X x ^ (n + 1) : MvPolynomial ι ℚ)
      = MvPolynomial.rename f w := h
  have hK : L = ((ofEqFunctor h' ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
          cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (GradedFactorization ι n _) (ComplexShape.up ℤ) 0).obj
          (arcFactorizationB n x x)) := hL
  clear hL
  subst hK
  obtain ⟨hF, hr⟩ := finite_and_finrank_cohomology_restrict_arcFactorization_self f hf n x h' e j
  by_cases hi : i = 0
  · subst hi
    obtain ⟨E⟩ := nonempty_homology_zero_map_single
      (ofEqFunctor h' ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙ cohomologyFunctor e j)
      (arcFactorizationB n x x)
    have E' : ((((ofEqFunctor h' ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙
        cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (GradedFactorization ι n _) (ComplexShape.up ℤ) 0).obj
        (arcFactorizationB n x x))).homology 0 : ModuleCat ℚ)
        ≃ₗ[ℚ] (((arcFactorizationB n x x).ofEq h').restrict f hf).cohomology e j := E
    refine ⟨Module.Finite.equiv E'.symm, ?_⟩
    rw [LinearEquiv.finrank_eq E', hr]
    simp
  · have hs := subsingleton_homology_map_single
      (ofEqFunctor h' ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ⋙ cohomologyFunctor e j)
      (arcFactorizationB n x x) i hi
    exact ⟨inferInstance, by
      rw [if_neg fun h => hi h.1]
      exact Module.finrank_zero_of_subsingleton⟩

/-- The complex of a marked diagram without end points, with one mark `x` in all, whose only
tensor factor is the factorization `L^x_x` of an arc from `x` to itself: the resulting complex of
graded rational vector spaces has homology of dimension one in cohomological degree `0`, odd
parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and none elsewhere. -/
theorem finite_and_finrank_homology_complex_of_pieces_eq_arc {a b : ℕ} (D : TangleB.PD a b)
    (O : D.Orientation) (m : Marking D) [Unique (m.Mark O)] [IsEmpty (Fin a ⊕ Fin b)] (n : ℕ)
    (x : m.Mark O)
    (hp : complex.pieces n D O m = [complex.Piece.ofFactorization (arcFactorizationB n x x)])
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (j : ℤ)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n D O m ε hε))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  unfold complex complex.strict at hL
  exact finite_and_finrank_homology_of_eq_singleton_arc (m.boundaryMark O)
    (m.boundaryMark_injective O) x (complex.pieces n D O m) hp
    (complex.tensorList_pieces_fst n D O m ε hε) e j L hL i

/-- The complex of a closed diagram without crossings whose one component carries one mark, for
any orientation and any `n`: the resulting complex of graded rational vector spaces has homology
of dimension one in cohomological degree `0`, odd parity and each of the degrees
`1 - n, 3 - n, …, n - 1`, and none elsewhere.  These are the values for the same diagram without
marks: the mark can be removed. -/
theorem finite_and_finrank_homology_complex_of_loopMarks_eq_one (D : Diagram.PD)
    (O : (TangleB.PD.ofLinkCode D).Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 1)
    (m : Marking (TangleB.PD.ofLinkCode D)) (hm : ∀ l, m.loopMarks l = 1)
    (n : ℕ) (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, O.out (Sum.inr p) = ε p) (e : ZMod 2) (j : ℤ)
    (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex n (TangleB.PD.ofLinkCode D) O m ε hε))
    (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  obtain ⟨N, ed, h1, h2, ov, h3, l⟩ := D
  have hc' : N = 0 := hc
  have hl' : l = 1 := hl
  subst hc'
  subst hl'
  have hsub : ∀ l, Subsingleton (Fin (m.loopMarks l)) := fun l => by
    rw [hm l]
    infer_instance
  let x : m.Mark O := m.loopMark O 0 ⟨0, by rw [hm]; exact Nat.one_pos⟩
  have hU : ∀ y : m.Mark O, y = x := by
    rintro (p | ⟨d, r⟩ | ⟨l, r⟩)
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · exact d.1.elim (fun d => d.1.elim0) fun p => p.elim (fun i => i.elim0) fun i => i.elim0
    · obtain rfl : l = 0 := Subsingleton.elim _ _
      exact congrArg (fun r => m.loopMark O 0 r) ((hsub 0).elim _ _)
  let _ : Unique (m.Mark O) := ⟨⟨x⟩, hU⟩
  have hp : complex.pieces n (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩) O m
      = [complex.Piece.ofFactorization (arcFactorizationB n x x)] := by
    have h1' : m.marklessLoops = [] := by
      unfold Marking.marklessLoops
      rw [List.filter_eq_nil_iff]
      intro l _
      simp [hm l]
    have hlen : (m.arcs O).length = 1 := by
      unfold Marking.arcs allDarts
      simp [Marking.loopArcs, hm]
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 hlen
    have hpx : p = (x, x) := Prod.ext (hU _) (hU _)
    unfold complex.pieces
    rw [h1', hp, hpx]
    simp
  exact finite_and_finrank_homology_complex_of_pieces_eq_arc
    (TangleB.PD.ofLinkCode ⟨0, ed, h1, h2, ov, h3, 1⟩) O m n x hp ε hε e j L hL i

end KhovanovRozansky
