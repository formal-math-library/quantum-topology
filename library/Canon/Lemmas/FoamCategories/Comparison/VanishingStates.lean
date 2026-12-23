/-
States with a segment of more than `n` strands have no homology.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageFamily

/-!
# States without homology

A factor with a contraction makes every tensor product that contains it exact.  The web of a
crossing at a state with a segment of more than `n` strands has a contraction, so at a tuple of
states of a stage that does not fit the family has no homology.

* `FoamCat.ColouredKR.exists_contraction_ofWeb_map`: the contraction of a web.
* `FoamCat.ColouredKR.ker_totalD_le_range_of_contraction`: a contraction at one place.
* `FoamCat.ker_totalD_stage_le_range`: at a tuple that does not fit every cycle is a boundary.
* `FoamCat.homologyPart_stage_eq_bot`: **a tuple that does not fit has no homology**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

namespace ColouredKR

variable {k σ : Type} [CommRing k] {m : ℕ}

/-- **A contraction at one factor of a tensor product**, anticommuting with the differentials of
the others, makes it exact. -/
theorem ker_totalD_le_range_of_contraction (F : Fin m → Factor k σ)
    (hflip : ∀ l g u, (F l).d g u ≠ 0 → (F l).parity u = (F l).parity g + 1) (i : Fin m)
    (s : (F i).Gen → (F i).Gen →₀ MvPolynomial σ k)
    (hs : ∀ g u, s g u ≠ 0 → (F i).parity u = (F i).parity g + 1)
    (hid : ∀ g, Finsupp.linearCombination (MvPolynomial σ k) (F i).d (s g) +
      Finsupp.linearCombination (MvPolynomial σ k) s ((F i).d g) = Finsupp.single g 1) :
    LinearMap.ker (totalD F) ≤ LinearMap.range (totalD F) := by
  classical
  set c : ∀ l, (F l).Gen → (F l).Gen →₀ MvPolynomial σ k := fun l => (F l).d
  set c' : ∀ l, (F l).Gen → (F l).Gen →₀ MvPolynomial σ k := Function.update c i s with hc'
  have hc'i : c' i = s := Function.update_self _ _ _
  set sg : Fin m → (∀ l, (F l).Gen) → ℤ := fun l g => ((parityBefore F g l).negOnePow : ℤ)
  have hupd : ∀ (g : ∀ l, (F l).Gen) l l' (u : (F l).Gen),
      (F l).parity u = (F l).parity (g l) + 1 →
        sg l' (Function.update g l u) = (if l < l' then -1 else 1) * sg l' g := by
    intro g l l' u hu
    simp only [sg, parityBefore, sum_update (fun l x => (((F l).parity x).val : ℤ)) g l u,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · rw [negOnePow_parity_add, if_neg (by rw [hu]; simp)]
    · simp
  have hsu : ∀ (g : ∀ l, (F l).Gen) u, u ∈ (c' i (g i)).support →
      (F i).parity u = (F i).parity (g i) + 1 := fun g u hu =>
    hs _ u (by rw [hc'i] at hu; exact Finsupp.mem_support_iff.1 hu)
  set T : Fin m → Total F →ₗ[MvPolynomial σ k] Total F := fun l =>
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => sg l h • (c l (h l)).mapDomain (Function.update h l)
  set H : Total F →ₗ[MvPolynomial σ k] Total F :=
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => sg i h • (c' i (h i)).mapDomain (Function.update h i)
  have hD : totalD F = ∑ l, T l := Finsupp.lhom_ext fun g p => by
    simp only [totalD, T, LinearMap.sum_apply, Finsupp.linearCombination_single, Finset.smul_sum]
    rfl
  have hT : ∀ l g, T l (Finsupp.single g 1) =
      sg l g • (c l (g l)).mapDomain (Function.update g l) := fun l g => by
    simp only [T, Finsupp.linearCombination_single, one_smul]
  have hH : ∀ g, H (Finsupp.single g 1) =
      sg i g • (c' i (g i)).mapDomain (Function.update g i) := fun g => by
    simp only [H, Finsupp.linearCombination_single, one_smul]
  have hone : ∀ g, H (totalD F (Finsupp.single g 1)) + totalD F (H (Finsupp.single g 1)) =
      Finsupp.single g 1 := by
    intro g
    rw [hD, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib,
      Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · rw [hT, hH,
        show H (sg i g • (c i (g i)).mapDomain (Function.update g i)) = _ from
          slot_self (sg i) (sg i) c c' g i fun u hu => by
            rw [hupd g i i u (hflip _ _ _ (Finsupp.mem_support_iff.1 hu)), if_neg (lt_irrefl i),
              one_mul],
        show T i (sg i g • (c' i (g i)).mapDomain (Function.update g i)) = _ from
          slot_self (sg i) (sg i) c' c g i fun u hu => by
            rw [hupd g i i u (hsu g u hu), if_neg (lt_irrefl i), one_mul],
        ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, one_smul,
        ← Finsupp.mapDomain_add, hc'i, add_comm, hid, Finsupp.mapDomain_single,
        Function.update_eq_self]
    · rw [hT, hH, show H (sg l g • (c l (g l)).mapDomain (Function.update g l)) = _ from
          slot_comm (sg l) (sg i) c c' g hl (-1) fun u hu v hv => ?_,
        neg_one_smul, neg_add_cancel]
      rw [hupd g l i u (hflip _ _ _ (Finsupp.mem_support_iff.1 hu)), hupd g i l v (hsu g v hv)]
      rcases lt_or_gt_of_ne hl with h | h <;> simp [h, h.not_gt] <;> ring
  intro x hx
  refine ⟨H x, ?_⟩
  have h := LinearMap.congr_fun (show H ∘ₗ totalD F + totalD F ∘ₗ H = LinearMap.id from
    Finsupp.lhom_ext' fun g => LinearMap.ext_ring (hone g)) x
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    show totalD F x = 0 from hx, map_zero, zero_add] at h
  exact h

/-- Where every cycle is a boundary there is no homology. -/
theorem homologyPart_eq_bot_of_le {F : Fin m → Factor k σ}
    (h : LinearMap.ker (totalD F) ≤ LinearMap.range (totalD F)) (wt : σ → ℤ) (ε : ZMod 2)
    (j d : ℤ) : homologyPart F wt ε j d = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).2 (h hx)

variable {B P τ : Type} {col : B → ℕ} {colP : P → ℕ}

/-- `d` of the factor of a web flips the parity, also carried along a homomorphism. -/
theorem parity_d_ofWeb_map {W : MarkedWeb B col} {φ : B → P} {hφ : ∀ b, colP (φ b) = col b}
    {N : ℕ} {ψ : MvPolynomial (Σ p, Fin (colP p)) k →+* MvPolynomial τ k}
    (g u : ((Factor.ofWeb k N W φ hφ).map ψ).Gen)
    (hne : ((Factor.ofWeb k N W φ hφ).map ψ).d g u ≠ 0) :
    ((Factor.ofWeb k N W φ hφ).map ψ).parity u =
      ((Factor.ofWeb k N W φ hφ).map ψ).parity g + 1 :=
  not_imp_comm.1 (expand_differential_mem (k := k) (φ := φ) (hφ := hφ) N g u).1 fun e =>
    hne ((congrArg ψ e).trans (map_zero ψ))

/-- **The factor of a web with a vertex of more than `N` strands has a contraction**, also after
carrying its coefficients along a homomorphism. -/
theorem exists_contraction_ofWeb_map {K : Type} [Field K] [CharZero K] {W : MarkedWeb B col}
    (φ : B → P) (hφ : ∀ b, colP (φ b) = col b) {N : ℕ}
    (ψ : MvPolynomial (Σ p, Fin (colP p)) K →+* MvPolynomial τ K)
    (v : Fin W.numVertices) (hv : N < W.size v) :
    ∃ s : ((Factor.ofWeb K N W φ hφ).map ψ).Gen →
        ((Factor.ofWeb K N W φ hφ).map ψ).Gen →₀ MvPolynomial τ K,
      (∀ g u, s g u ≠ 0 → ((Factor.ofWeb K N W φ hφ).map ψ).parity u =
        ((Factor.ofWeb K N W φ hφ).map ψ).parity g + 1) ∧
      ∀ g, Finsupp.linearCombination (MvPolynomial τ K) ((Factor.ofWeb K N W φ hφ).map ψ).d (s g) +
        Finsupp.linearCombination (MvPolynomial τ K) s (((Factor.ofWeb K N W φ hφ).map ψ).d g) =
          Finsupp.single g 1 := by
  classical
  obtain ⟨h, hlin, hhom, hid⟩ := W.isNullHomotopic_id_of_size (K := K) N v hv
  refine ⟨fun g => (expand W φ hφ (h (basisElement K W g))).mapRange ψ (map_zero ψ),
    fun g u hne => ?_, fun g => ?_⟩
  · exact not_imp_comm.1 (expand_mem_gradedPiece (φ := φ) (hφ := hφ)
      (hhom _ _ _ (basisElement_mem_piece N g)) u).1 fun e =>
        hne ((congrArg ψ e).trans (map_zero ψ))
  · have e := LinearMap.congr_fun hid (basisElement K W g)
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply] at e
    have hg : expand W φ hφ (basisElement K W g) = Finsupp.single g 1 :=
      expand_basisElement' g
    refine (congrArg₂ (· + ·) (linearCombination_mapRange ψ _ _)
      (linearCombination_mapRange ψ _ _)).trans ?_
    rw [← Finsupp.mapRange_add (map_add ψ)]
    refine Eq.trans (congrArg (Finsupp.mapRange ψ (map_zero ψ)) (Eq.trans ?_ hg)) ?_
    · refine (congrArg₂ (· + ·) (linearCombination_expand (isBoundaryLinear_differential N) _)
        (linearCombination_expand hlin _)).trans ?_
      exact (expand_add _ _).symm.trans (congrArg (expand W φ hφ) ((add_comm _ _).trans e.symm))
    · simp

end ColouredKR

variable {n : ℕ}

/-- A state of a layer that does not fit, where some state does, has a vertex of more than `n`
strands in its middle. -/
theorem TokenLayer.exists_lt_size_coreWeb : ∀ (l : TokenLayer n) (t₀ t : State l),
    Fitting l t₀ → ¬ Fitting l t → ∃ v, n < (pieceWeb l t (.inr (.inr ()))).size v
  | (_, .inl f, _), _, _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, _, h => absurd trivial h
  | (_, .inr (.inr (.inl _)), _), _, _, _, h => absurd trivial h
  | (p, .inr (.inr (.inr (x, y, o))), q), t₀, t, h₀, h =>
    ⟨(0 : Fin 4), by
      have h' : ¬ y.colour + t.1 ≤ n := fun e => h ⟨h₀.1, h₀.2.1, e⟩
      show n < y.colour + (t.1 : ℕ) + 0
      omega⟩

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)} (h : IsTokenPath u ls v)
  (hL : 0 < ls.length)
  (hf : ∀ i : Fin ls.length, ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)

/-- **At a tuple of states that does not fit every cycle of the family of a stage is a
boundary.** -/
theorem ker_totalD_stage_le_range {K : Type} [Field K] [CharZero K] (τ : StageStates ls)
    {i : Fin ls.length} (hi : ¬ TokenLayer.Fitting _ (τ i)) :
    let F := mappedResolution n
      (killEnds K (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf K n) (stageStateEquiv h hL hf K n τ)
    LinearMap.ker (totalD F) ≤ LinearMap.range (totalD F) := by
  intro F₀
  let ψ := (killEnds K (endColour (u.map tokenLabel) (v.map tokenLabel))
    (innerColour u ls)).toRingHom
  let F : Fin (pieceCount ls) → Factor K (Σ s, Fin (innerColour u ls s)) := fun l =>
    (Factor.ofWeb K n (stagePieces ls τ l) (pieceMark h hL (stagePieceEquiv ls l))
      (colour_pieceMark h hL hf _)).map ψ
  have hF : F₀ = F :=
    funext fun l => TokenLayer.web_piecePlace n ψ _ (stagePieceEquiv ls l).2 (pieceMark h hL _)
      (colour_pieceMark h hL hf _) (τ (stagePieceEquiv ls l).1)
  obtain ⟨t₀, ht₀⟩ := hf i
  obtain ⟨w, hw⟩ := TokenLayer.exists_lt_size_coreWeb _ t₀ (τ i) ht₀ hi
  obtain ⟨l, hl⟩ := (stagePieceEquiv ls).surjective ⟨i, .inr (.inr ())⟩
  have key : ∀ x : StagePieceIndex ls, x = ⟨i, .inr (.inr ())⟩ →
      ∃ w, n < (TokenLayer.pieceWeb _ (τ x.1) x.2).size w := by
    rintro x rfl
    exact ⟨w, hw⟩
  obtain ⟨w', hw'⟩ := key _ hl
  obtain ⟨s, hs, hid⟩ := exists_contraction_ofWeb_map (W := stagePieces ls τ l)
    (pieceMark h hL (stagePieceEquiv ls l)) (colour_pieceMark h hL hf _) ψ w' hw'
  rw [hF]
  exact ker_totalD_le_range_of_contraction F (fun _ => parity_d_ofWeb_map) l s hs hid

/-- **At a tuple of states that does not fit the family of a stage has no homology.** -/
theorem homologyPart_stage_eq_bot {K : Type} [Field K] [CharZero K] (τ : StageStates ls)
    {i : Fin ls.length} (hi : ¬ TokenLayer.Fitting _ (τ i)) (ε : ZMod 2) (j d : ℤ) :
    homologyPart (mappedResolution n
      (killEnds K (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf K n) (stageStateEquiv h hL hf K n τ)) MarkedWeb.varDegree ε j d = ⊥ :=
  homologyPart_eq_bot_of_le (ker_totalD_stage_le_range h hL hf τ hi) _ ε j d

end FoamCat

end
