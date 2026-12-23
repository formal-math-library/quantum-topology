/-
The coloured homology of a circle of one colour.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramComplex
import Canon.Lemmas.FoamCategories.Comparison.MarkExclusion
import Canon.Lemmas.FoamCategories.CrossingLine.ClosedRing
import Canon.Lemmas.FoamCategories.CrossingLine.Purity

/-!
# The homology of a coloured circle

After one of its two arcs is left out, the circle of colour `a` is the Koszul factorization on
one alphabet with the rows `(∂_j p_{N+1}, 0)`.  Powers of all variables lie in the ideal `J` of
the derivatives, so its cycles are concentrated at the set of all rows and the homology is the
quotient by `J`, in the parity `a` and shifted by `-a (N - a)`.

* `FurtherTheory.ColouredUnknot.criticalPiece`: a weight of the quotient by the derivatives.
* `FurtherTheory.ColouredUnknot.totalHomology_raising`: a Koszul factor with zero right entries.
* `FurtherTheory.ColouredUnknot.homology_circle`: **the homology of a circle of two arcs**.
-/

noncomputable section

open MvPolynomial FoamCat FoamCat.ColouredKR

namespace FurtherTheory.ColouredUnknot

section Raising

variable {k σ : Type} [Field k] {c : ℕ}

/-- A multiple of an entry is the value at the full set of a raised element. -/
theorem exists_raising_eq_single {A : Fin c → MvPolynomial σ k} {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range A)) :
    ∃ y, Koszul.raising A y = Finsupp.single Finset.univ p := by
  suffices h : Ideal.span (Set.range A) ≤
      (LinearMap.range (Koszul.raising A)).comap (Finsupp.lsingle Finset.univ) from h hp
  rw [Ideal.span_le]
  rintro _ ⟨r, rfl⟩
  refine ⟨Finsupp.single (Finset.univ.erase r)
    (Koszul.placeSign (Finset.univ.erase r) r : MvPolynomial σ k), ?_⟩
  refine Finsupp.ext fun T => ?_
  simp only [Koszul.raising, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Koszul.wedge_apply, smul_eq_mul, Finsupp.lsingle_apply]
  rw [Finset.sum_eq_single r]
  · by_cases hT : T = Finset.univ
    · subst hT
      simp [Koszul.placeSign_mul_self]
    · rw [Finsupp.single_eq_of_ne' (Ne.symm hT)]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne', mul_zero, mul_zero]
        intro e
        exact hT (by rw [← Finset.insert_erase h, ← e, Finset.insert_erase (Finset.mem_univ r)])
      · exact mul_zero _
  · intro s _ hs
    split_ifs with h
    · rw [Finsupp.single_eq_of_ne', mul_zero, mul_zero]
      intro e
      have : s ∈ Finset.univ.erase r := Finset.mem_erase.2 ⟨hs, Finset.mem_univ _⟩
      rw [e] at this
      exact Finset.notMem_erase s T this
    · exact mul_zero _
  · simp

/-- The value of a raised element at the full set lies in the ideal of the entries. -/
theorem raising_univ_mem (A : Fin c → MvPolynomial σ k)
    (y : Finset (Fin c) →₀ MvPolynomial σ k) :
    Koszul.raising A y Finset.univ ∈ Ideal.span (Set.range A) := by
  simp only [Koszul.raising, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact sum_mem fun r _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, rfl⟩)

/-- The image of `C` modulo `B` is its image under a map that vanishes on it exactly at `B`. -/
theorem nonempty_map_equiv {R V W : Type*} [Ring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (C B : Submodule R V) (f : V →ₗ[R] W)
    (h : ∀ x ∈ C, x ∈ B ↔ f x = 0) : Nonempty (↥(C.map B.mkQ) ≃ₗ[R] ↥(C.map f)) := by
  have hk : LinearMap.ker (B.mkQ.domRestrict C) = LinearMap.ker (f.domRestrict C) := by
    ext x
    simpa using h x x.2
  exact ⟨(LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict C B.mkQ).symm).trans
    ((B.mkQ.domRestrict C).quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
      ((f.domRestrict C).quotKerEquivRange.trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict C f)))))⟩

/-- **One Koszul factor with zero right entries.**  If its cycles are concentrated at the full
set, its homology is the quotient by the left entries, at the parity and degree of that set. -/
theorem totalHomology_raising (wt : σ → ℤ) (F : Fin 1 → Factor k σ)
    {A : Fin c → MvPolynomial σ k} {e : (F 0).Gen ≃ Finset (Fin c)}
    (h : IsKoszulHead F A 0 e) (q : ℤ) (hq : (F 0).qDegree (e.symm Finset.univ) = q)
    (hconc : ∀ x, Koszul.raising A x = 0 → ∃ y, Koszul.AtLeast c (x - Koszul.raising A y)) :
    (∀ ε i j, (ε ≠ (c : ZMod 2) ∨ i ≠ 0) → Subsingleton (totalHomology F wt ε i j)) ∧
      ∀ j, Nonempty (totalHomology F wt (c : ZMod 2) 0 j ≃ₗ[k]
        ↥((weightedHomogeneousSubmodule k wt (j - q)).map
          (Ideal.Quotient.mkₐ k (Ideal.span (Set.range A))).toLinearMap)) := by
  classical
  let J := Ideal.span (Set.range A)
  let g₀ : ∀ i : Fin 0, (F i.succ).Gen := fun i => i.elim0
  have hg : ∀ g : ∀ i : Fin 0, (F i.succ).Gen, g = g₀ := fun g => funext fun i => i.elim0
  let top := join e g₀ Finset.univ
  have hdiff : Koszul.differential A (0 : Fin c → MvPolynomial σ k) = Koszul.raising A := by
    rw [Koszul.differential_eq]
    simp [Koszul.lowering]
  have hD : ∀ x S, totalD F x (join e g₀ S) = Koszul.raising A (peel e x g₀) S := fun x S => by
    have hz : totalD (fun i : Fin 0 => F i.succ) = 0 :=
      Finsupp.lhom_ext fun g p => by simp [totalD]
    rw [← peel_apply, (peel_totalD h x S).1 g₀, hdiff, hz]
    simp
  have hδ : totalDelta F = 0 := Finsupp.lhom_ext fun g p => by
    rw [totalDelta, Finsupp.linearCombination_single, Fin.sum_univ_one, h.δ_eq]
    simp
  have hext : ∀ x y : Total F, peel e x g₀ = peel e y g₀ → x = y := fun x y hxy =>
    (peel e).injective (Finsupp.ext fun g => by rw [hg g]; exact hxy)
  have hP : ∀ z, ∃ x : Total F, peel e x g₀ = z := fun z =>
    ⟨(peel e).symm (Finsupp.single g₀ z), by simp⟩
  have hker : ∀ x, totalD F x = 0 → Koszul.raising A (peel e x g₀) = 0 := fun x hx =>
    Finsupp.ext fun S => by rw [← hD, hx]; rfl
  have hB : ∀ ε i j, coboundaries F wt ε i j =
      LinearMap.range ((totalD F).restrictScalars k) := fun ε i j => by
    simp [coboundaries, hδ]
  have hmem : ∀ ε i j x, x ∈ coboundaries F wt ε i j → x top ∈ J := fun ε i j x hx => by
    rw [hB] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [LinearMap.restrictScalars_apply, hD]
    exact raising_univ_mem A _
  have hred : ∀ ε i j x, totalD F x = 0 → x top ∈ J → x ∈ coboundaries F wt ε i j := by
    intro ε i j x hx hxJ
    obtain ⟨y, hy⟩ := hconc _ (hker x hx)
    set x' := peel e x g₀ - Koszul.raising A y with hx'
    have hsingle : x' = Finsupp.single Finset.univ (x' Finset.univ) := Finsupp.ext fun S => by
      by_cases hS : S = Finset.univ
      · subst hS
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' (Ne.symm hS)]
        refine hy S ?_
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
        simpa using this
    obtain ⟨z, hz⟩ := exists_raising_eq_single (A := A) (p := x' Finset.univ) <| by
      rw [hx', Finsupp.sub_apply]
      exact sub_mem hxJ (raising_univ_mem A y)
    obtain ⟨u, hu⟩ := hP (y + z)
    rw [hB]
    refine ⟨u, hext _ _ (Finsupp.ext fun S => ?_)⟩
    rw [peel_apply, LinearMap.restrictScalars_apply, hD, hu, map_add, hz, ← hsingle, hx',
      add_sub_cancel]
  have hcyc : ∀ {ε i j x}, x ∈ cocycles F wt ε i j →
      x ∈ totalPiece F wt ε i j ∧ totalD F x = 0 := fun hx => ⟨hx.1.1, hx.1.2⟩
  refine ⟨fun ε i j hne => ⟨fun a b => Subtype.ext ?_⟩, fun j => ?_⟩
  · have hzero : ∀ w : totalHomology F wt ε i j, w.1 = 0 := fun w => by
      obtain ⟨x, hx, hxw⟩ := w.2
      rw [← hxw]
      refine (Submodule.Quotient.mk_eq_zero _).2 (hred ε i j x (hcyc hx).2 ?_)
      rw [((hcyc hx).1 top).1 fun hh => ?_]
      · exact zero_mem _
      · rw [Fin.sum_univ_one, Fin.sum_univ_one, h.parity_eq, h.homDegree_eq] at hh
        rw [show e (top 0) = Finset.univ from e.apply_symm_apply _] at hh
        rcases hne with hε | hi
        · exact hε (by simpa using hh.1.symm)
        · exact hi hh.2.symm
    rw [hzero a, hzero b]
  · let C := cocycles F wt (c : ZMod 2) 0 j
    let f : Total F →ₗ[k] MvPolynomial σ k ⧸ J :=
      (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ Finsupp.lapply top
    have hfg : ∀ x ∈ C, x ∈ coboundaries F wt (c : ZMod 2) 0 j ↔ f x = 0 := fun x hx => by
      simp only [f, LinearMap.comp_apply, Finsupp.lapply_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨hmem _ _ _ x, hred _ _ _ x (hcyc hx).2⟩
    have hf : C.map f = (weightedHomogeneousSubmodule k wt (j - q)).map
        (Ideal.Quotient.mkₐ k J).toLinearMap := by
      have htop : (∑ l, (F l).qDegree (top l)) = q := by
        rw [Fin.sum_univ_one]
        exact hq
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨x top, htop ▸ ((hcyc hx).1 top).2, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hd0 : totalD F (Finsupp.single top p) = 0 := by
          refine hext _ _ (Finsupp.ext fun S => ?_)
          rw [peel_apply, hD, map_zero]
          have hpeel : peel e (Finsupp.single top p) g₀ = Finsupp.single Finset.univ p :=
            Finsupp.ext fun T => by
              rw [peel_apply]
              by_cases hT : T = Finset.univ
              · subst hT
                simp [top]
              · rw [Finsupp.single_eq_of_ne' (Ne.symm hT), Finsupp.single_eq_of_ne']
                exact fun E => hT (join_injective E).2.symm
          rw [hpeel]
          simp [Koszul.raising, Koszul.wedge]
        refine ⟨Finsupp.single top p, ⟨⟨fun w => ?_, hd0⟩, ⟨0, by simp [hδ]⟩⟩, ?_⟩
        · by_cases hw : w = top
          · subst hw
            refine ⟨fun hn => absurd ?_ hn, ?_⟩
            · rw [Fin.sum_univ_one, Fin.sum_univ_one, h.parity_eq, h.homDegree_eq,
                show e (top 0) = Finset.univ from e.apply_symm_apply _]
              simp
            · rw [Finsupp.single_eq_same, htop]
              exact hp
          · rw [Finsupp.single_eq_of_ne' (Ne.symm hw)]
            exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k wt _⟩
        · simp [f]
    obtain ⟨E⟩ := nonempty_map_equiv C (coboundaries F wt (c : ZMod 2) 0 j) f hfg
    exact ⟨E.trans (LinearEquiv.ofEq _ _ hf)⟩

end Raising

variable (k : Type) [Field k]

/-- The variables of one alphabet of `a` elementary symmetric polynomials. -/
abbrev Alphabet (a : ℕ) : Type :=
  Σ _ : Unit, Fin a

/-- The elementary symmetric polynomials of the alphabet. -/
def alphabetVar (a : ℕ) (i : Fin a) : MvPolynomial (Alphabet a) k :=
  X ⟨(), i⟩

/-- The derivative of `p_{N+1}` by `e_{j+1}`. -/
def derivativeEntry (a N : ℕ) (j : Fin a) : MvPolynomial (Alphabet a) k :=
  aeval (alphabetVar k a) (pderiv j (powerSumInElementary k a N))

/-- The ideal of the derivatives of the power sum. -/
def criticalIdeal (a N : ℕ) : Ideal (MvPolynomial (Alphabet a) k) :=
  Ideal.span (Set.range (derivativeEntry k a N))

/-- The classes of the homogeneous elements of weight `w` modulo the derivatives. -/
def criticalPiece (a N : ℕ) (w : ℤ) :
    Submodule k (MvPolynomial (Alphabet a) k ⧸ criticalIdeal k a N) :=
  (weightedHomogeneousSubmodule k MarkedWeb.varDegree w).map
    (Ideal.Quotient.mkₐ k (criticalIdeal k a N)).toLinearMap

variable {k}

/-- Powers of all the variables lie in the ideal of the derivatives. -/
theorem exists_pow_mem_criticalIdeal [CharZero k] {a N : ℕ} (v : Alphabet a) :
    ∃ e, (X v : MvPolynomial (Alphabet a) k) ^ e ∈ criticalIdeal k a N := by
  obtain ⟨e, he⟩ := isNilpotent_of_telescopingQuotient_eq_zero (k := k) (N := N)
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)))
    (fun i => Ideal.Quotient.mkₐ k (criticalIdeal k a N) (alphabetVar k a i))
    (fun j => by
      rw [show (fun i => Ideal.Quotient.mkₐ k (criticalIdeal k a N) (alphabetVar k a i)) =
          Ideal.Quotient.mkₐ k (criticalIdeal k a N) ∘ alphabetVar k a from rfl,
        ← map_telescopingQuotient, telescopingQuotient_self]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)) v.2
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_pow]
  exact he

/-- The cycles of the rows `(∂_j p, 0)` are concentrated at the full set. -/
theorem exists_atLeast_raising [CharZero k] {a N c : ℕ} (ι : Fin c ≃ Fin a)
    (x : Finset (Fin c) →₀ MvPolynomial (Alphabet a) k)
    (hx : Koszul.raising (derivativeEntry k a N ∘ ι) x = 0) :
    ∃ y, Koszul.AtLeast c (x - Koszul.raising (derivativeEntry k a N ∘ ι) y) := by
  classical
  have hd : Koszul.differential (derivativeEntry k a N ∘ ι)
      (0 : Fin c → MvPolynomial (Alphabet a) k) =
      Koszul.raising (derivativeEntry k a N ∘ ι) := by
    rw [Koszul.differential_eq]
    simp [Koszul.lowering]
  choose m hm using fun r : Fin c =>
    exists_pow_mem_criticalIdeal (k := k) (N := N) (⟨(), ι r⟩ : Alphabet a)
  have hbot : Ideal.span ((0 : Fin c → MvPolynomial (Alphabet a) k) ''
      ↑(∅ : Finset (Fin c))) = ⊥ := by
    simp
  rw [← hd] at hx ⊢
  refine Koszul.exists_atLeast_sub_differential (T₀ := ∅) (by simp) ?_ (fun r => by simp)
    (g := fun r => (X (⟨(), ι r⟩ : Alphabet a) : MvPolynomial (Alphabet a) k) ^ m r)
    (fun r => Ideal.mem_sup_left ?_) (fun r p hp => ?_) hx
  · refine fun x hsub h0 _ => ⟨0, fun _ _ => rfl, (map_zero _).trans (Finsupp.ext fun S => ?_)⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact h0.symm
    · exact (hsub S fun h => hS.ne_empty (Finset.subset_empty.1 h)).symm
  · rw [Set.range_comp, ι.surjective.range_eq, Set.image_univ]
    exact hm r
  · rw [hbot, bot_sup_eq] at hp ⊢
    refine mem_span_pow_of_X_pow_mul {s | s < r} (fun s => (⟨(), ι s⟩ : Alphabet a)) m
      (fun s hs e => ?_) (m r) hp
    exact (ne_of_lt hs) (ι.injective (eq_of_heq (Sigma.mk.inj_iff.1 e).2))

/-- A web without inner segments is a Koszul head, each set of rows in its own degree. -/
theorem exists_head_ofWeb {B P : Type} {col : B → ℕ} {colP : P → ℕ} {m N : ℕ}
    (W : MarkedWeb B col) [IsEmpty W.Inner] {φ : B → P} {hφ : ∀ b, colP (φ b) = col b}
    {F : Fin (m + 1) → Factor k (Σ p, Fin (colP p))} (hF : F 0 = Factor.ofWeb k N W φ hφ) :
    ∃ e : (F 0).Gen ≃ Finset (Fin W.numRows),
      IsKoszulHead F (fun r => segmentHom W φ hφ (W.rowLeft k N r))
        (fun r => segmentHom W φ hφ (W.rowRight k r)) e ∧
      ∀ S, (F 0).qDegree (e.symm S) = W.genDegree N S := by
  suffices H : ∀ G : Factor k (Σ p, Fin (colP p)), G = Factor.ofWeb k N W φ hφ →
      ∃ e : G.Gen ≃ Finset (Fin W.numRows),
        (∀ g, G.parity g = ((e g).card : ZMod 2)) ∧ (∀ g, G.homDegree g = 0) ∧
        (∀ g, G.d g = (Koszul.differential (fun r => segmentHom W φ hφ (W.rowLeft k N r))
          (fun r => segmentHom W φ hφ (W.rowRight k r)) (Finsupp.single (e g) 1)).mapDomain
            e.symm) ∧
        (∀ g, G.δ g = 0) ∧ ∀ S, G.qDegree (e.symm S) = W.genDegree N S by
    obtain ⟨e, h₁, h₂, h₃, h₄, h₅⟩ := H _ hF
    exact ⟨e, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩
  rintro _ rfl
  refine ⟨noInnerEquiv W, fun _ => rfl, fun _ => rfl, fun g => ?_, fun _ => rfl, fun S => ?_⟩
  · obtain ⟨S, μ⟩ := g
    obtain rfl : μ = 0 := Finsupp.ext fun v => isEmptyElim v.1
    change expand W φ hφ (W.differential k N (Finsupp.single S (W.innerMonomial k 0))) = _
    rw [show W.innerMonomial k 0 = 1 by simp [MarkedWeb.innerMonomial], expand_eq_mapRange]
    refine congrArg₂ Finsupp.mapDomain rfl ?_
    change Finsupp.mapRange _ _ _ = Koszul.differential _ _ (Finsupp.single S 1)
    rw [MarkedWeb.differential, Koszul.differential, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul]
    refine (map_sum (Finsupp.mapRange.addMonoidHom
      (AddMonoidHomClass.toAddMonoidHom (segmentHom W φ hφ))) _ _).trans ?_
    exact Finset.sum_congr rfl fun r _ =>
      (Finsupp.mapRange_single (hf := map_zero _)).trans
        (by simp [apply_ite (segmentHom W φ hφ)])
  · change W.genDegree N S + Finsupp.weight MarkedWeb.varDegree (0 : W.InnerVar →₀ ℕ) = _
    rw [map_zero, add_zero]

/-- The mark of an arc has as many rows as its colour. -/
theorem size_arcWeb (a : ℕ) (v : Fin (arcWeb a).numVertices) : (arcWeb a).size v = a := by
  simp [MarkedWeb.size, MarkedWeb.colour, arcWeb]

/-- The rows of an arc correspond to the indices below its colour. -/
def arcRows (a : ℕ) : Fin (arcWeb a).numRows ≃ Fin a :=
  finSigmaFinEquiv.symm.trans
    { toFun := fun r => Fin.cast (size_arcWeb a r.1) r.2
      invFun := fun i => ⟨(0 : Fin 1), Fin.cast (size_arcWeb a _).symm i⟩
      left_inv := fun _ => sigma_fin_ext (Subsingleton.elim (α := Fin 1) _ _) rfl
      right_inv := fun _ => Fin.ext rfl }

/-- An arc with both ends at one mark has the rows `(∂_j p, 0)`. -/
theorem segmentHom_loop (a N : ℕ) (φ : Fin 2 → Unit) (r : Fin (arcWeb a).numRows) :
    ColouredKR.segmentHom (k := k) (colP := fun _ : Unit => a) (arcWeb a) φ (fun _ => rfl)
        ((arcWeb a).rowLeft k N r) = derivativeEntry k a N (arcRows a r) ∧
      ColouredKR.segmentHom (k := k) (colP := fun _ : Unit => a) (arcWeb a) φ (fun _ => rfl)
        ((arcWeb a).rowRight k r) = 0 := by
  refine ⟨?_, ?_⟩
  · set v := ((arcWeb a).row r).1
    have hb : ∀ (b : Fin 2) (i : Fin ((arcWeb a).size v)),
        ColouredKR.segmentHom (k := k) (colP := fun _ : Unit => a) (arcWeb a) φ (fun _ => rfl)
            ((arcWeb a).esymmUnion k [Sum.inl b] ((i : ℕ) + 1)) =
          alphabetVar k a (Fin.cast (size_arcWeb a v) i) := fun b i => by
      have hi : (i : ℕ) < a := (size_arcWeb a v).le.trans' i.isLt
      rw [show (arcWeb a).esymmUnion k [Sum.inl b] ((i : ℕ) + 1) =
          ((arcWeb a).unionPoly k [Sum.inl b]).coeff ((i : ℕ) + 1) from rfl,
        MarkedWeb.unionPoly_singleton, coeff_succ_segmentPoly,
        dif_pos (show (i : ℕ) < (arcWeb a).colour (Sum.inl b) from hi)]
      simp only [ColouredKR.segmentHom, AlgHom.comp_apply, rename_X, boundaryAt]
      rfl
    rw [MarkedWeb.rowLeft, map_telescopingQuotient]
    have key : ∀ (s : ℕ) (hs : s = a) (i : Fin s),
        telescopingQuotient k (powerSumInElementary k s N) (alphabetVar k a ∘ Fin.cast hs)
            (alphabetVar k a ∘ Fin.cast hs) i =
          derivativeEntry k a N (Fin.cast hs i) := by
      rintro s rfl i
      exact telescopingQuotient_self _ _ _
    refine Eq.trans ?_ (key _ (size_arcWeb a v) ((arcWeb a).row r).2)
    congr 1 <;> funext i <;> exact hb _ i
  · obtain ⟨h, e⟩ := segmentHom_arc_rowRight (k := k) (colP := fun _ : Unit => a) a φ
      (fun _ => rfl) r
    rw [e]
    exact sub_eq_zero.2 (congrArg X (sigma_fin_ext (Subsingleton.elim _ _) rfl))

/-- The degree of the set of all rows of an arc. -/
theorem genDegree_arcWeb_univ (a N : ℕ) :
    (arcWeb a).genDegree N Finset.univ = -((a : ℤ) * ((N : ℤ) - a)) := by
  have hs : (arcWeb a).shift = 0 := by
    simp [MarkedWeb.shift, arcWeb, MarkedWeb.pairProductSum, MarkedWeb.colour]
  have hr : ∀ r, (arcWeb a).rowDegree N r = 2 * ((arcRows a r : ℕ) + 1 : ℤ) - N - 1 := fun _ => rfl
  rw [MarkedWeb.genDegree, hs, zero_add, Finset.sum_congr rfl fun r _ => hr r,
    Equiv.sum_comp (arcRows a) fun i : Fin a => 2 * ((i : ℕ) + 1 : ℤ) - N - 1,
    Fin.sum_univ_eq_sum_range fun i : ℕ => 2 * ((i : ℤ) + 1) - N - 1]
  clear hs hr
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The homology of a circle.**  Two marks of colour `a` joined by two opposite arcs have zero
homology outside the parity `a` and the homological degree `0`, where it is the quotient of the
alphabet by the derivatives of `p_{N+1}`, shifted by `-a (N - a)`. -/
theorem homology_circle [CharZero k] {P : Type} {colP : P → ℕ} {a N : ℕ} {γ : ℤ}
    (p q : P) (hne : p ≠ q) (hP : ∀ x, x = p ∨ x = q) (hcol : ∀ x, colP x = a)
    (F : Fin 2 → Factor k (Σ x, Fin (colP x)))
    (h0 : F 0 = Arc.factor k N (⟨(p, q), (hcol p).trans (hcol q).symm⟩ : Arc colP))
    (h1 : F 1 = Arc.factor k N (⟨(q, p), (hcol q).trans (hcol p).symm⟩ : Arc colP))
    (hT : IsTotalComplex F MarkedWeb.varDegree γ) :
    (∀ ε i j, (ε ≠ (a : ZMod 2) ∨ i ≠ 0) →
        Subsingleton (totalHomology F MarkedWeb.varDegree ε i j)) ∧
      ∀ j, Nonempty (totalHomology F MarkedWeb.varDegree (a : ZMod 2) 0 j ≃ₗ[k]
        ↥(criticalPiece k a N (j + (a : ℤ) * ((N : ℤ) - a)))) := by
  classical
  let π : P → Unit := fun _ => ()
  have hπ : ∀ x, (fun _ : Unit => a) (π x) = colP x := fun x => (hcol x).symm
  obtain ⟨-, hiso⟩ := transfer_arc (colQ := fun _ : Unit => a) hT _ h0 hne π hπ (fun _ => ⟨p, rfl⟩) rfl
    fun x y _ hx hy => ((hP x).resolve_left hx).trans ((hP y).resolve_left hy).symm
  set F' : Fin 1 → Factor k (Alphabet a) :=
    fun i => (F i.succ).map (pushHom k π hπ).toRingHom
  have hF' : F' 0 = Factor.ofWeb k N (arcWeb a) (fun _ => ()) (fun _ => rfl) := by
    refine (congrArg (Factor.map · _) h1).trans ((Arc.factor_map π hπ N _).trans ?_)
    rw [Arc.factor]
  obtain ⟨e, he, hdeg⟩ := exists_head_ofWeb (arcWeb a) hF'
  rw [funext fun r => (segmentHom_loop (k := k) a N (fun _ => ()) r).1,
    funext fun r => (segmentHom_loop (k := k) a N (fun _ => ()) r).2] at he
  have hc : (arcWeb a).numRows = a := by
    simpa using Fintype.card_congr (arcRows a)
  have hconc := exists_atLeast_raising (k := k) (N := N) (arcRows a)
  obtain ⟨hzero, hline⟩ := totalHomology_raising MarkedWeb.varDegree F' he _
    ((hdeg Finset.univ).trans (genDegree_arcWeb_univ a N)) hconc
  have hspan : Ideal.span (Set.range fun r => derivativeEntry k a N (arcRows a r)) =
      criticalIdeal k a N :=
    congrArg Ideal.span ((arcRows a).surjective.range_comp (derivativeEntry k a N))
  refine ⟨fun ε i j h => ?_, fun j => ?_⟩
  · have := hzero ε i j (by rwa [hc])
    exact (hiso ε i j).some.toEquiv.subsingleton
  · have := hline j
    rw [hspan, hc, sub_neg_eq_add] at this
    exact ⟨(hiso _ _ _).some.trans this.some⟩

end FurtherTheory.ColouredUnknot

end
