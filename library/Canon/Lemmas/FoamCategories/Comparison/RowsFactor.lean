/-
Koszul factors given by their rows.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorLists
import Canon.Lemmas.FoamCategories.Comparison.KoszulHead
import Canon.Lemmas.FoamCategories.Comparison.KoszulSystem

/-!
# Koszul factors given by their rows

A Koszul factorization can stand as a tensor factor of a complex of factorizations.  When it is
the first factor, twists of its rows and the renaming of its basis keep the homology.

* `FoamCat.ColouredKR.Factor.ofRows`: the factor of given rows.
* `FoamCat.ColouredKR.sameTotal_twist`: two first factors with rows related by twists.
-/

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ : Type} [CommRing k] {wt : σ → ℤ} {γ : ℤ} {c : ℕ}

/-- The degree of a set of rows with right entries of degrees `d` in a factor shifted by `s`. -/
def rowsDegree (γ s : ℤ) (d : Fin c → ℤ) (S : Finset (Fin c)) : ℤ :=
  s + ∑ r ∈ S, (d r - γ)

/-- The factor of the rows `(a r, b r)`, the right entries of degrees `d`, shifted by `s`. -/
noncomputable def Factor.ofRows (γ s : ℤ) (d : Fin c → ℤ) (a b : Fin c → MvPolynomial σ k) :
    Factor k σ :=
  ⟨Finset (Fin c), fun S =>
    (((S.card : ZMod 2), 0, rowsDegree γ s d S), differential a b (Finsupp.single S 1), 0)⟩

/-- A factor given by rows is a Koszul head. -/
theorem isKoszulHead_ofRows {m : ℕ} {F : Fin (m + 1) → Factor k σ} {s : ℤ} {d : Fin c → ℤ}
    {a b : Fin c → MvPolynomial σ k} (hF : F 0 = Factor.ofRows γ s d a b) :
    ∃ e : (F 0).Gen ≃ Finset (Fin c),
      IsKoszulHead F a b e ∧ ∀ S, (F 0).qDegree (e.symm S) = rowsDegree γ s d S := by
  suffices H : ∀ G : Factor k σ, G = Factor.ofRows γ s d a b → ∃ e : G.Gen ≃ Finset (Fin c),
      (∀ g, G.parity g = ((e g).card : ZMod 2)) ∧ (∀ g, G.homDegree g = 0) ∧
        (∀ g, G.d g = (differential a b (Finsupp.single (e g) 1)).mapDomain e.symm) ∧
        (∀ g, G.δ g = 0) ∧ ∀ S, G.qDegree (e.symm S) = rowsDegree γ s d S by
    obtain ⟨e, h₁, h₂, h₃, h₄, h₅⟩ := H _ hF
    exact ⟨e, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩
  rintro _ rfl
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => Finsupp.mapDomain_id.symm,
    fun _ => rfl, fun _ => rfl⟩

section Head

variable {m : ℕ} (F : Fin (m + 1) → Factor k σ) (e : (F 0).Gen ≃ Finset (Fin c))

/-- A generator of the rows of the first factor on the tensor product. -/
noncomputable def headGen (z : Fin c ⊕ Fin c) : Module.End (MvPolynomial σ k) (Total F) :=
  (peel e).symm.conj (Finsupp.mapRange.linearMap (generator z))

/-- The coefficients of a generator applied to an element. -/
theorem peel_headGen (z : Fin c ⊕ Fin c) (x : Total F) (g : ∀ i : Fin m, (F i.succ).Gen) :
    peel e (headGen F e z x) g = generator z (peel e x g) := by
  simp [headGen, LinearEquiv.conj_apply]

/-- The generators satisfy the relations. -/
theorem isCliffordSystem_headGen : IsCliffordSystem (headGen F e) where
  anticomm x y := LinearMap.ext fun v => (peel e).injective <| Finsupp.ext fun g => by
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, map_add,
      Finsupp.add_apply, peel_headGen, peel_headGen, peel_headGen, peel_headGen]
    refine (LinearMap.congr_fun (isCliffordSystem.anticomm x y) (peel e v g)).trans ?_
    split_ifs <;> simp
  sq x := LinearMap.ext fun v => (peel e).injective <| Finsupp.ext fun g => by
    rw [Module.End.mul_apply, peel_headGen, peel_headGen, LinearMap.zero_apply, map_zero]
    exact LinearMap.congr_fun (isCliffordSystem.sq x) (peel e v g)

end Head

/-- A generator reads one coefficient, up to a sign. -/
theorem exists_generator_apply (γ : ℤ) (z : Fin c ⊕ Fin c) (S : Finset (Fin c)) :
    ∃ (U : Finset (Fin c)) (κ : MvPolynomial σ k),
      (∀ y : Finset (Fin c) →₀ MvPolynomial σ k, generator z y S = κ * y U) ∧
      IsWeightedHomogeneous wt κ 0 ∧
      (κ = 0 ∨ ((-1 : MvPolynomial σ k) ^ S.card = -(-1) ^ U.card ∧
        (S.card : ZMod 2) = U.card + 1 ∧ ∀ (d : Fin c → ℤ) (s : ℤ), rowsDegree γ s d S =
          rowsDegree γ s d U + Sum.elim (fun r => d r - γ) (fun r => γ - d r) z)) := by
  classical
  have hhom : ∀ (T : Finset (Fin c)) (r : Fin c),
      IsWeightedHomogeneous wt (placeSign T r : MvPolynomial σ k) 0 := fun T r => by
    rcases neg_one_pow_eq_or (MvPolynomial σ k) (T.filter (· < r)).card with h | h <;>
      simp only [placeSign, h]
    · exact isWeightedHomogeneous_one k wt
    · exact (isWeightedHomogeneous_one k wt).neg
  rcases z with r | r <;> by_cases hr : r ∈ S
  · refine ⟨S.erase r, placeSign (S.erase r) r, fun y => by simp [generator, wedge_apply, hr],
      hhom _ _, Or.inr ⟨?_, ?_, fun d s => ?_⟩⟩
    · rw [← Finset.card_erase_add_one hr, pow_succ, mul_neg_one]
    · rw [← Finset.card_erase_add_one hr]
      push_cast
      rfl
    · simp only [rowsDegree, ← Finset.sum_erase_add _ _ hr, Sum.elim_inl]
      ring
  · exact ⟨S, 0, fun y => by simp [generator, wedge_apply, hr],
      isWeightedHomogeneous_zero k wt _, Or.inl rfl⟩
  · exact ⟨S, 0, fun y => by simp [generator, contract_apply, hr],
      isWeightedHomogeneous_zero k wt _, Or.inl rfl⟩
  · refine ⟨insert r S, placeSign (insert r S) r,
      fun y => by simp [generator, contract_apply, hr],
      hhom _ _, Or.inr ⟨?_, ?_, fun d s => ?_⟩⟩
    · rw [Finset.card_insert_of_notMem hr, pow_succ, mul_neg_one, neg_neg]
    · rw [Finset.card_insert_of_notMem hr]
      push_cast
      rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    · simp only [rowsDegree, Finset.sum_insert hr, Sum.elim_inr]
      ring

section Head

variable {m : ℕ} {F : Fin (m + 1) → Factor k σ} {e : (F 0).Gen ≃ Finset (Fin c)}
  {a b : Fin c → MvPolynomial σ k} {s : ℤ} {d : Fin c → ℤ}

/-- The degrees of a basis element by its parts. -/
theorem sum_join (h : IsKoszulHead F a b e) (g : ∀ i : Fin m, (F i.succ).Gen)
    (S : Finset (Fin c)) :
    ∑ l, (F l).parity (join e g S l) = S.card + ∑ l : Fin m, (F l.succ).parity (g l) ∧
      ∑ l, (F l).homDegree (join e g S l) = ∑ l : Fin m, (F l.succ).homDegree (g l) ∧
      ∑ l, (F l).qDegree (join e g S l) =
        (F 0).qDegree (e.symm S) + ∑ l : Fin m, (F l.succ).qDegree (g l) := by
  simp [Fin.sum_univ_succ, h.parity_eq, h.homDegree_eq, join]

/-- The parts of the head at a generator. -/
theorem coordAt_headGen {z : Fin c ⊕ Fin c} {S U : Finset (Fin c)} {κ : MvPolynomial σ k}
    (hκ : ∀ y : Finset (Fin c) →₀ MvPolynomial σ k, generator z y S = κ * y U) (x : Total F) :
    coordAt e S (headGen F e z x) = κ • coordAt e U x := by
  refine Finsupp.ext fun g => ?_
  rw [coordAt_apply, ← peel_apply, peel_headGen, hκ, Finsupp.smul_apply, smul_eq_mul,
    coordAt_apply, peel_apply]

/-- A homogeneous twist keeps the pieces. -/
theorem twist_mem_totalPiece (h : IsKoszulHead F a b e)
    (hq : ∀ S, (F 0).qDegree (e.symm S) = rowsDegree γ s d S)
    (t : KoszulTwist (MvPolynomial σ k) (Fin c))
    (ht : t.IsHomogeneous wt (entryDegree (2 * γ) d) (2 * γ)) {ε : ZMod 2} {i j : ℤ}
    {x : Total F} (hx : x ∈ totalPiece F wt ε i j) :
    t.op (headGen F e) x ∈ totalPiece F wt ε i j := by
  refine add_mem hx fun w => ?_
  obtain ⟨g, S, rfl⟩ : ∃ g S, w = join e g S :=
    ⟨_, _, ((joinEquiv e).apply_symm_apply w).symm⟩
  obtain ⟨T, κ, hκ, hκh, hT⟩ := exists_generator_apply (k := k) (wt := wt) γ t.fst S
  obtain ⟨U, μ, hμ, hμh, hU⟩ := exists_generator_apply (k := k) (wt := wt) γ t.snd T
  have hv : (t.coef • (headGen F e t.fst * headGen F e t.snd)) x (join e g S) =
      t.coef * (κ * (μ * x (join e g U))) := by
    rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, Module.End.mul_apply, ← peel_apply,
      peel_headGen, hκ, peel_headGen, hμ, peel_apply]
  rw [hv]
  rcases hT with rfl | ⟨-, hT, hTd⟩
  · rw [zero_mul, mul_zero]
    exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k wt _⟩
  rcases hU with rfl | ⟨-, hU, hUd⟩
  · rw [zero_mul, mul_zero, mul_zero]
    exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k wt _⟩
  obtain ⟨hx₁, hx₂⟩ := hx (join e g U)
  constructor
  · intro hne
    suffices hz : x (join e g U) = 0 by rw [hz, mul_zero, mul_zero, mul_zero]
    refine hx₁ fun hc => hne ?_
    simp only [Fin.sum_univ_succ, h.parity_eq, h.homDegree_eq] at hc ⊢
    simp only [join, Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply] at hc ⊢
    refine ⟨?_, hc.2⟩
    rw [hT, hU, add_assoc (U.card : ZMod 2), show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    exact hc.1
  · convert (show IsWeightedHomogeneous wt t.coef _ from ht).mul (hκh.mul (hμh.mul hx₂)) using 1
    simp only [Fin.sum_univ_succ, join, Fin.cons_zero, Fin.cons_succ, hq, hTd, hUd]
    rcases t.fst with r | r <;> rcases t.snd with r' | r' <;>
      simp only [entryDegree, Sum.elim_inl, Sum.elim_inr] <;> ring

/-- **Twists of the rows of the first factor are realised by an automorphism.** -/
theorem exists_twistEquiv (h : IsKoszulHead F a b e)
    (hq : ∀ S, (F 0).qDegree (e.symm S) = rowsDegree γ s d S) {a' b' : Fin c → MvPolynomial σ k}
    (ht : TwistsTo wt (2 * γ) d (Sum.elim a b) (Sum.elim a' b')) :
    ∃ E : Total F ≃ₗ[MvPolynomial σ k] Total F,
      (∀ x g S, peel e (E (totalD F x)) g S = differential a' b' (peel e (E x) g) S +
        (-1) ^ S.card * totalD (fun i : Fin m => F i.succ) (coordAt e S (E x)) g) ∧
      (∀ x, E (totalDelta F x) = totalDelta F (E x)) ∧
      ∀ ε i j, ∀ x ∈ totalPiece F wt ε i j, E x ∈ totalPiece F wt ε i j := by
  classical
  obtain ⟨T, hTh, hTa⟩ := ht
  let D : Module.End (MvPolynomial σ k) (Total F) :=
    totalD F - ∑ z, Sum.elim a b z • headGen F e z
  have hsum : ∀ (f : Fin c ⊕ Fin c → MvPolynomial σ k) (x : Total F)
      (g : ∀ i : Fin m, (F i.succ).Gen), peel e ((∑ z, f z • headGen F e z) x) g =
        differential (fun r => f (Sum.inl r)) (fun r => f (Sum.inr r)) (peel e x g) := by
    intro f x g
    rw [← sum_smul_generator, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
      Finsupp.finsetSum_apply]
    simp [peel_headGen]
  have hD : ∀ x g S, peel e (D x) g S =
      (-1) ^ S.card * totalD (fun i : Fin m => F i.succ) (coordAt e S x) g := fun x g S => by
    rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, Finsupp.sub_apply,
      (peel_totalD h x S).1 g, hsum]
    simp
  have hanti : ∀ z x, D (headGen F e z x) = -headGen F e z (D x) := fun z x => by
    refine (peel e).injective (Finsupp.ext fun g => Finsupp.ext fun S => ?_)
    obtain ⟨U, κ, hκ, -, hsign⟩ := exists_generator_apply (k := k) (wt := wt) γ z S
    rw [map_neg, Finsupp.neg_apply, Finsupp.neg_apply, hD, coordAt_headGen hκ, peel_headGen, hκ,
      hD, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rcases hsign with rfl | ⟨hs, -, -⟩
    · simp
    · rw [hs]
      ring
  have hδ : ∀ z x, totalDelta F (headGen F e z x) = headGen F e z (totalDelta F x) := fun z x => by
    refine (peel e).injective (Finsupp.ext fun g => Finsupp.ext fun S => ?_)
    obtain ⟨U, κ, hκ, -, -⟩ := exists_generator_apply (k := k) (wt := wt) γ z S
    rw [peel_apply, ← coordAt_apply, (peel_totalD h _ S).2, coordAt_headGen hκ, map_smul,
      peel_headGen, hκ, peel_apply, ← coordAt_apply, (peel_totalD h x U).2, Finsupp.smul_apply,
      smul_eq_mul]
  obtain ⟨E, hE, hEd⟩ :=
    (isCliffordSystem_headGen F e).exists_equiv T (Sum.elim a b) D hanti
  rw [hTa] at hEd
  refine ⟨E, fun x g S => ?_, fun x => ?_, fun ε i j x hx => ?_⟩
  · have e₀ : totalD F x = (∑ z, Sum.elim a b z • headGen F e z + D) x := by simp [D]
    rw [e₀, hEd, LinearMap.add_apply, map_add, Finsupp.add_apply, Finsupp.add_apply, hsum, hD]
    rfl
  · have hc := KoszulTwist.opList_intertwine (γ := headGen F e) (γ' := headGen F e) id
      (totalDelta F).toAddMonoidHom 1 (fun z m => by simp [hδ]) 
      (fun p m => LinearMap.map_smul (totalDelta F) p m) T x
    rw [show KoszulTwist.map (ι := Fin c) (id : MvPolynomial σ k → MvPolynomial σ k) = id from rfl,
      List.map_id] at hc
    rw [hE, hE]
    exact hc.symm
  · rw [hE]
    clear hTa hE hEd
    induction T generalizing x with
    | nil => exact hx
    | cons t T ih =>
      exact ih (fun t' ht' => hTh t' (List.mem_cons_of_mem t ht')) _
        (twist_mem_totalPiece h hq t (hTh t List.mem_cons_self) hx)

end Head

variable {L : List (Factor k σ)} {G G' : Factor k σ} {a b a' b' : Fin c → MvPolynomial σ k}
  {s : ℤ} {d : Fin c → ℤ}

/-- **First factors with rows related by twists have the same homology.** -/
theorem sameTotal_twist {e : G.Gen ≃ Finset (Fin c)} {e' : G'.Gen ≃ Finset (Fin c)}
    (h : IsKoszulHead (listFamily (G :: L)) a b e)
    (h' : IsKoszulHead (listFamily (G' :: L)) a' b' e')
    (hq : ∀ S, G.qDegree (e.symm S) = rowsDegree γ s d S)
    (hq' : ∀ S, G'.qDegree (e'.symm S) = rowsDegree γ s d S)
    (ht : TwistsTo wt (2 * γ) d (Sum.elim a b) (Sum.elim a' b')) :
    SameTotal wt wt γ (listFamily (G :: L)) (listFamily (G' :: L)) := by
  classical
  intro hT
  obtain ⟨E, hEd, hEδ, hEp⟩ := exists_twistEquiv h hq ht
  let ι : Total (listFamily (G :: L)) ≃ₗ[MvPolynomial σ k] Total (listFamily (G' :: L)) :=
    (peel (F := listFamily (G :: L)) e).trans (peel (F := listFamily (G' :: L)) e').symm
  have hpeel : ∀ x, peel (F := listFamily (G' :: L)) e' (ι x) =
      peel (F := listFamily (G :: L)) e x := fun x =>
    (peel (F := listFamily (G' :: L)) e').apply_symm_apply _
  have hcoord : ∀ x S, coordAt (F := listFamily (G' :: L)) e' S (ι x) =
      coordAt (F := listFamily (G :: L)) e S x := fun x S =>
    Finsupp.ext fun g => congrFun (congrArg (fun y => (y g : Finset (Fin c) → _)) (hpeel x)) S
  refine transfer_totalHomology_bijective hT
    ((E.trans ι).toLinearMap.restrictScalars k) (fun x => ?_) (fun x => ?_) ?_
    (E.trans ι).bijective
  · refine (peel (F := listFamily (G' :: L)) e').injective (Finsupp.ext fun g => Finsupp.ext
      fun S => ?_)
    refine ((congrArg (fun y => y g S) (hpeel _)).trans (hEd x g S)).trans
      (((peel_totalD h' (ι (E x)) S).1 g).trans ?_).symm
    rw [hpeel, hcoord]
    rfl
  · refine (peel (F := listFamily (G' :: L)) e').injective (Finsupp.ext fun g => Finsupp.ext
      fun S => ?_)
    change coordAt (F := listFamily (G' :: L)) e' S (ι (E _)) g =
      coordAt (F := listFamily (G' :: L)) e' S (totalDelta _ (ι (E x))) g
    rw [(peel_totalD h' _ S).2, hcoord, hcoord, hEδ, (peel_totalD h _ S).2]
    rfl
  · intro ε i j x hx w
    obtain ⟨g, S, rfl⟩ : ∃ g S, w = join (F := listFamily (G' :: L)) e' g S :=
      ⟨_, _, ((joinEquiv (F := listFamily (G' :: L)) e').apply_symm_apply w).symm⟩
    have hw := hEp ε i j x hx (join (F := listFamily (G :: L)) e g S)
    have hv : ι (E x) (join (F := listFamily (G' :: L)) e' g S) =
        E x (join (F := listFamily (G :: L)) e g S) :=
      congrArg (fun y => y g S) (hpeel (E x))
    change (_ → ι (E x) _ = 0) ∧ IsWeightedHomogeneous wt (ι (E x) _) _
    rw [hv]
    obtain ⟨p₁, p₂, p₃⟩ := sum_join h g S
    obtain ⟨p₁', p₂', p₃'⟩ := sum_join h' g S
    rw [p₁, p₂, p₃] at hw
    refine ⟨fun hne => hw.1 fun hc => hne ⟨p₁'.trans hc.1, p₂'.trans hc.2⟩, ?_⟩
    convert hw.2 using 2
    exact p₃'.trans (congrArg (· + _) ((hq' S).trans (hq S).symm))

end FoamCat.ColouredKR
