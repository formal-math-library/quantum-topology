/-
Two products of divided powers of distant colours exchange.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarCells
import Canon.Lemmas.FoamCategories.Invariance.FarKarExchange
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# Two products of divided powers of distant colours exchange

For sequences of divided powers `W` and `V` whose colours are distant from each other
(`FoamCat.IsDistant`) the composites of their 1-morphisms in the two orders are isomorphic by a
2-morphism of degree `0` given by the crossing of the blocks (`FoamCat.exists_farWordIso`).  It
commutes with the idempotents and with the 2-morphisms given at every weight by spans that pass
the strands of the other sequence (`FoamCat.hcomp₂B_comp_farWord`), and the scalars of cups and
caps do not change across distant colours (`FoamCat.cupScale_add_wtDiv`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KacMoody.Spanning

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- Two colours are distant for a Cartan datum: they are distant for `Q` and their Cartan entries
vanish. -/
structure IsDistant (Q : I → I → MvPolynomial (Fin 2) k) (C : QuantumGroup.CartanDatum I)
    (i j : I) : Prop extends IsFarPair Q i j where
  /-- The Cartan entry vanishes. -/
  cartan_eq : C.cartan i j = 0
  /-- The Cartan entry in the other order vanishes. -/
  cartan_eq' : C.cartan j i = 0

/-- Being distant is symmetric. -/
theorem IsDistant.symm {C : QuantumGroup.CartanDatum I} {i j : I} (hd : IsDistant Q C i j) :
    IsDistant Q C j i :=
  ⟨hd.toIsFarPair.symm, hd.cartan_eq', hd.cartan_eq⟩

/-- The colours of two sequences of divided powers are distant from each other. -/
def IsDistantSeq (Q : I → I → MvPolynomial (Fin 2) k) (C : QuantumGroup.CartanDatum I)
    (W V : List (ℤˣ × I × ℕ)) : Prop :=
  ∀ s ∈ W, ∀ t ∈ V, IsDistant Q C s.2.1 t.2.1

variable {C : QuantumGroup.CartanDatum I} {W W₁ V V₁ : List (ℤˣ × I × ℕ)}

/-- Distant sequences stay distant in the other order. -/
theorem IsDistantSeq.symm (hWV : IsDistantSeq Q C W V) : IsDistantSeq Q C V W :=
  fun s hs t ht => (hWV t ht s hs).symm

/-- A letter of the plain word has the colour of a member of the sequence. -/
theorem exists_of_mem_plainWord {x : Letter I} (hx : x ∈ plainWord W) :
    ∃ s ∈ W, x.2 = s.2.1 := by
  obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.1 hx
  exact ⟨s, hs, by rw [List.eq_of_mem_replicate hxs]⟩

/-- The plain words of distant sequences are far apart. -/
theorem IsDistantSeq.isFarWords (hWV : IsDistantSeq Q C W V) :
    IsFarWords Q (plainWord W) (plainWord V) := fun x hx y hy => by
  obtain ⟨s, hs, hxs⟩ := exists_of_mem_plainWord hx
  obtain ⟨t, ht, hyt⟩ := exists_of_mem_plainWord hy
  rw [hxs, hyt]
  exact (hWV s hs t ht).toIsFarPair

/-- Between the letters of distant sequences the Cartan entries vanish. -/
theorem IsDistantSeq.cartan_eq_zero (hWV : IsDistantSeq Q C W V) :
    ∀ x ∈ plainWord W, ∀ y ∈ plainWord V, C.cartan x.2 y.2 = 0 ∧ C.cartan y.2 x.2 = 0 :=
  fun x hx y hy => by
    obtain ⟨s, hs, hxs⟩ := exists_of_mem_plainWord hx
    obtain ⟨t, ht, hyt⟩ := exists_of_mem_plainWord hy
    rw [hxs, hyt]
    exact ⟨(hWV s hs t ht).cartan_eq, (hWV s hs t ht).cartan_eq'⟩

section Scalars

variable (hα : ∀ i j, h i (α j) = C.cartan i j) (hc : IsBubbleCompatible α h Q c) {i : I}

include hα hc

/-- The bubble parameter of a colour does not change along distant colours. -/
theorem bubble_add_wtDiv : ∀ V : List (ℤˣ × I × ℕ), (∀ t ∈ V, IsDistant Q C i t.2.1) →
    ∀ μ : X, c (μ + QuantumGroup.Udot.wtDiv α V) i = c μ i
  | [], _, μ => by simp [QuantumGroup.Udot.wtDiv]
  | t :: V, hV, μ => by
    have hj := hV t (by simp)
    have hstep : ∀ μ : X, c (μ + α t.2.1) i = c μ i := fun μ => by
      refine Units.ext ?_
      rw [hc.2 μ i t.2.1 hj.ne, hα, hj.cartan_eq, hj.eq_one]
      simp
    have hz : ∀ (z : ℤ) (μ : X), c (μ + z • α t.2.1) i = c μ i := by
      intro z
      induction z with
      | zero => simp
      | succ n ih => exact fun μ => by rw [add_smul, one_smul, ← add_assoc, hstep, ih]
      | pred n ih =>
        exact fun μ => by
          rw [← hstep (μ + (-(n : ℤ) - 1) • α t.2.1), add_assoc, sub_smul, one_smul,
            sub_add_cancel, ih]
    have ih := bubble_add_wtDiv V (fun t ht => hV t (by simp [ht]))
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.sum_cons] at ih ⊢
    rw [← add_assoc, ih, hz]

variable (ε : ℤˣ) (b : ℕ) {lam mu : X}
  (hV : lam + QuantumGroup.Udot.wtDiv α V = mu) (hd : ∀ t ∈ V, IsDistant Q C i t.2.1)

include hV hd

/-- The bubble parameters to the right of a cup agree across distant colours. -/
theorem bubble_wordAct_replicate_add_wtDiv :
    c (wordAct (act α) (List.replicate b (-ε, i)) mu) i =
      c (wordAct (act α) (List.replicate b (-ε, i)) lam) i := by
  have hp : List.replicate b (-ε, i) = plainWord [(-ε, i, b)] := by simp [plainWord]
  rw [hp, wordAct_plainWord, wordAct_plainWord, ← hV, add_right_comm,
    bubble_add_wtDiv hα hc V hd]

/-- The scalars of cups agree across distant colours. -/
theorem cupScale_add_wtDiv :
    cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) mu) =
      cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) := by
  simp only [cupScale, bubble_wordAct_replicate_add_wtDiv hα hc ε b hV hd]

/-- The scalars of caps agree across distant colours. -/
theorem capScale_add_wtDiv :
    capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) mu) =
      capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) := by
  simp only [capScale, bubble_wordAct_replicate_add_wtDiv hα hc ε b hV hd]

end Scalars

/-- A family of spans between the idempotents of two sequences. -/
def sandwichFamily (w w' : List (ℤˣ × I × ℕ)) (D : X → PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (μ : X) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  seqIdem k α μ w [] * D μ * seqIdem k α μ w' []

variable {lam mu mu' nu : X}

variable [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R]
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hWV : IsDistantSeq Q C W V)
  (hW : lam + QuantumGroup.Udot.wtDiv α W = mu) (hV : mu + QuantumGroup.Udot.wtDiv α V = nu)
  (hV' : lam + QuantumGroup.Udot.wtDiv α V = mu') (hW' : mu' + QuantumGroup.Udot.wtDiv α W = nu)

variable (R) in
/-- The 1-morphism of the plain word of a sequence. -/
abbrev seqHom (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu :=
  divHom w lam mu hw

include hcore hleft hα hWV in
/-- **The two composites of distant sequences are isomorphic in degree `0`.** -/
theorem exists_farWordIso :
    ∃ θ : seqHom R W lam mu hW ≫ seqHom R V mu nu hV ≅
        seqHom R V lam mu' hV' ≫ seqHom R W mu' nu hW',
      opOf θ.hom = farRect lam [] (plainWord V) (plainWord W) [] ∧
      (∃ m hm, m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 ∧
        θ.hom = cell _ _ m hm) ∧
      ∃ m hm, m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 ∧
        θ.inv = cell _ _ m hm := by
  obtain ⟨m, hm, hd, e⟩ := exists_farCell (f := seqHom R W lam mu hW)
    (g := seqHom R V mu nu hV) (g' := seqHom R V lam mu' hV') (f' := seqHom R W mu' nu hW') C hα
    rfl rfl hWV.symm.cartan_eq_zero
  obtain ⟨m', hm', hd', e'⟩ := exists_farCell (f := seqHom R V lam mu' hV')
    (g := seqHom R W mu' nu hW') (g' := seqHom R W lam mu hW) (f' := seqHom R V mu nu hV) C hα
    rfl rfl hWV.cartan_eq_zero
  exact ⟨{ hom := cell _ _ m hm
           inv := cell _ _ m' hm'
           hom_inv_id := opOf_farRect_comp (h := h) (c := c) (f := seqHom R W lam mu hW)
             (g := seqHom R V mu nu hV) (g' := seqHom R V lam mu' hV')
             (f' := seqHom R W mu' nu hW') rfl rfl hWV.symm.isFarWords e e'
           inv_hom_id := opOf_farRect_comp (h := h) (c := c) (f := seqHom R V lam mu' hV')
             (g := seqHom R W mu' nu hW') (g' := seqHom R W lam mu hW)
             (f' := seqHom R V mu nu hV) rfl rfl hWV.isFarWords e' e },
    e, ⟨m, hm, hd, rfl⟩, m', hm', hd', rfl⟩

variable {M N : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
  (hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu) (hV₁ : mu + QuantumGroup.Udot.wtDiv α V₁ = nu)
  (hV₁' : lam + QuantumGroup.Udot.wtDiv α V₁ = mu')
  (hW₁' : mu' + QuantumGroup.Udot.wtDiv α W₁ = nu)

include hcore hleft hα hWV in
/-- **The exchange commutes with families of spans that pass the other sequence.** -/
theorem hcomp₂B_comp_farWord (hW₁V : IsDistantSeq Q C W₁ V)
    (hMm : ∀ μ, M μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      (plainWord W) (plainWord W₁))
    (hM : ∀ l ∈ plainWord V, CellPasses α R lam M (plainWord W) (plainWord W₁) l)
    (hNm : ∀ μ, N μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      (plainWord V) (plainWord V₁))
    (hN : ∀ l ∈ plainWord W₁, CellPasses α R lam N (plainWord V) (plainWord V₁) l)
    {θ : seqHom R W lam mu hW ≫ seqHom R V mu nu hV ⟶
      seqHom R V lam mu' hV' ≫ seqHom R W mu' nu hW'}
    {θ₁ : seqHom R W₁ lam mu hW₁ ≫ seqHom R V₁ mu nu hV₁ ⟶
      seqHom R V₁ lam mu' hV₁' ≫ seqHom R W₁ mu' nu hW₁'}
    (hθ : opOf θ = farRect lam [] (plainWord V) (plainWord W) [])
    (hθ₁ : opOf θ₁ = farRect lam [] (plainWord V₁) (plainWord W₁) []) :
    hcomp₂B (cell (seqHom R W lam mu hW) (seqHom R W₁ lam mu hW₁) (M lam) (hMm lam))
        (cell (seqHom R V mu nu hV) (seqHom R V₁ mu nu hV₁) (N mu) (hNm mu)) ≫ θ₁ =
      θ ≫ hcomp₂B (cell (seqHom R V lam mu' hV') (seqHom R V₁ lam mu' hV₁') (N lam) (hNm lam))
        (cell (seqHom R W mu' nu hW') (seqHom R W₁ mu' nu hW₁') (M mu') (hMm mu')) := by
  obtain ⟨m, hm, -, e⟩ := exists_farCell (f := seqHom R W₁ lam mu hW₁)
    (g := seqHom R V mu nu hV) (g' := seqHom R V lam mu' hV') (f' := seqHom R W₁ mu' nu hW₁') C hα
    rfl rfl hW₁V.symm.cartan_eq_zero
  have ht : ∀ {U U₁ : List (ℤˣ × I × ℕ)} {x y : X}, x + QuantumGroup.Udot.wtDiv α U = y →
      x + QuantumGroup.Udot.wtDiv α U₁ = y → ∀ μ : X,
        wordAct (act α) (plainWord U) μ = wordAct (act α) (plainWord U₁) μ := fun hU hU₁ μ => by
    rw [wordAct_plainWord, wordAct_plainWord, add_left_cancel (hU.trans hU₁.symm)]
  refine hcomp₂B_comp_of_whisker (θ₁₀ := cell _ _ m hm) ?_ ?_
  · exact whiskerRight_comp_farCell (h := h) (c := c) (f := seqHom R W lam mu hW)
      (f₁ := seqHom R W₁ lam mu hW₁) (g := seqHom R V mu nu hV) (g' := seqHom R V lam mu' hV')
      (f' := seqHom R W mu' nu hW') (f₁' := seqHom R W₁ mu' nu hW₁') rfl rfl
      hWV.symm.isFarWords hW₁V.symm.isFarWords ⟨ht hW hW₁, M, hMm, fun _ _ => rfl⟩ hM hθ e _ _
  · exact whiskerLeft_comp_farCell (f := seqHom R W₁ lam mu hW₁) (g := seqHom R V mu nu hV)
      (g₁ := seqHom R V₁ mu nu hV₁) (g' := seqHom R V lam mu' hV')
      (g₁' := seqHom R V₁ lam mu' hV₁') (f' := seqHom R W₁ mu' nu hW₁') rfl rfl
      ⟨ht hV hV₁, N, hNm, fun _ _ => rfl⟩ hN e hθ₁ _ _

omit hcore hleft in
/-- A span between two idempotents is one span. -/
theorem divIdem_comp_cell_comp_divIdem {D : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hD : D lam ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord W) (plainWord W₁))
    (hm : sandwichFamily (α := α) W W₁ D lam ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord W) (plainWord W₁)) :
    KacMoody.divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) W lam mu hW ≫
        cell (seqHom R W lam mu hW) (seqHom R W₁ lam mu hW₁) (D lam) hD ≫
          KacMoody.divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) W₁ lam
            mu hW₁ =
      cell (seqHom R W lam mu hW) (seqHom R W₁ lam mu hW₁) (sandwichFamily (α := α) W W₁ D lam)
        hm := by
  unfold KacMoody.divIdem
  exact Hom₂.mk_congr (mul_assoc _ _ _).symm

include hcore hleft in
/-- A sandwich passes what its middle passes. -/
theorem cellPasses_sandwichFamily {a : X} {l : Letter I}
    {D : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hl : ∀ s ∈ W, IsFarPair Q s.2.1 l.2) (hl₁ : ∀ s ∈ W₁, IsFarPair Q s.2.1 l.2)
    (hD : CellPasses α R a D (plainWord W) (plainWord W₁) l) :
    CellPasses α R a (sandwichFamily (α := α) W W₁ D) (plainWord W) (plainWord W₁) l :=
  (((cellPasses_seqIdem (h := h) (c := c) W [] hl).congr (List.nil_append _)
    (List.nil_append _)).mul hD).mul
      ((cellPasses_seqIdem (h := h) (c := c) W₁ [] hl₁).congr (List.nil_append _)
        (List.nil_append _))

end FoamCat

end
