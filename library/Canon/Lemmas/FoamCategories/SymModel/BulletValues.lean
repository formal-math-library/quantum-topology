/-
The identity of a sequence of n-labels is not zero in nFoam•.
-/
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.FoamCalculus.Pieces
import Canon.Lemmas.FoamCategories.SymModel.Sound
import Mathlib.Algebra.Polynomial.Roots

/-!
# The value of the identity of `n`-labelled uprights modulo `n` dots

For distinct pigments `x` a dot of a `1`-facet is a root of `∏ (T - x_i)`, so the `n`-th power of
a dot differs from a relation by lower powers.  Among closed foams of degree zero those lower
powers have negative degree; when these vanish, so does the value of every consequence of
`dot ^ n`.

* `FoamCat.SymModel.stateOp_proj_bulletRel`: such a consequence has degree `0` part of value zero.
* `FoamCat.SymModel.eq_zero_of_smul_one_mem_bulletIdeal`: only the multiple zero of the identity of
  `n`-labelled uprights vanishes in `nFoam•`.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp Polynomial

variable {k : Type*} [Field k] {n : ℕ} {x : Fin n → k}

/-- The product of `T - x_i` vanishes at a dot of a `1`-facet. -/
theorem stateOp_aeval_dot {L R : List ℕ} {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : webOk (some (eraseZeros (L ++ [1] ++ R))) c)
    (hs : IsPath (succStep webSucc) [] c c' s) :
    stateOp (foamLoc x) (aeval (pieceCell k L (.dot 1 0) R) (∏ i, (X - C (x i)))) (single s 1) =
      0 := by
  obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
  obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hM
  obtain ⟨-, rfl⟩ := hs
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
  have h := stateOp_dot x (R := R) (CR := CR) hL hS (0 : Fin 1)
  rw [show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl, elemOn_singleton] at h
  rw [aeval_eq_sum_range, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]
  change ∑ r ∈ _, _ • stateOp (foamLoc x) (_ ^ r) (single (pathOf [CL ++ [{i}] ++ CR]) 1) = 0
  simp only [stateOp_pow_eq_smul x _ _ h, smul_smul, ← Finset.sum_smul]
  rw [← eval_eq_sum_range, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_smul]

variable {o : Option (List ℕ)} {v₀ : List (List (Finset (Fin n))) →₀ k}

/-- **A consequence of `dot ^ n`** has a degree `0` part of value zero on `v₀`, when the closed
foams of negative degree have. -/
theorem stateOp_proj_bulletRel
    (hv₀ : v₀ ∈ supported k k {s | IsPathState (succStep webSucc) webOk o [] s})
    (H : ∀ d < 0, ∀ m ∈ foamCells k n o [] [],
      m ∈ PreCell.homogeneousPart k FoamGen.degree d → stateOp (foamLoc x) m v₀ = 0)
    {u v : List WebStep} {L R : List ℕ}
    (ho : wordAct (webAct n) v o = some (eraseZeros (L ++ [1] ++ R))) {α β : FoamCell k}
    (hα : α ∈ foamCells k n o [] (u ++ v)) (hβ : β ∈ foamCells k n o (u ++ v) []) :
    stateOp (foamLoc x) (proj k FoamGen.degree 0
      (α * whisk k u v (pieceCell k L (.dot 1 0) R ^ n) * β)) v₀ = 0 := by
  have hD : pieceCell k L (.dot 1 0) R ∈ foamCells k n (wordAct (webAct n) v o) [] [] :=
    ho.symm ▸ pieceCell_dot_mem L 1 0 R
  have hdeg : ∀ r : ℕ, whisk k u v (pieceCell k L (.dot 1 0) R ^ r) ∈
      PreCell.homogeneousPart k FoamGen.degree (r * 2) := fun r =>
    (FoamHomogeneous.isDeg_whisk u v (FoamHomogeneous.of_eq
      (FoamHomogeneous.isDeg_pow (FoamHomogeneous.isDeg_pieceCell L (.dot 1 0) R) r)
      (by simp [FoamGen.degree]))).mem
  have hW : ∀ r : ℕ, whisk k u v (pieceCell k L (.dot 1 0) R ^ r) ∈
      foamCells k n o (u ++ v) (u ++ v) := fun r => by
    simpa using whisk_mem_cells u v (pow_mem_cells hD r)
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨d, hd, rfl⟩ := hα
    induction hβ using Submodule.span_induction with
    | mem β hβ =>
      obtain ⟨e, he, rfl⟩ := hβ
      have hdeg' := fun r : ℕ => mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (prod_mem_homogeneousPart (k := k) (gdeg := FoamGen.degree) d) (hdeg r))
        (prod_mem_homogeneousPart e)
      rw [proj_of_mem (hdeg' n)]
      split_ifs with h₀
      · set D := pieceCell k L (.dot 1 0) R
        set P : k[X] := ∏ i, (X - C (x i)) with hP
        have hn : P.natDegree = n := by simp [hP]
        have hlead : P.coeff n = 1 := by
          conv_lhs => rw [← hn]
          exact (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)).coeff_natDegree
        have key : stateOp (foamLoc x)
            ((d.map (FreeAlgebra.ι k)).prod * whisk k u v (aeval D P) *
              (e.map (FreeAlgebra.ι k)).prod) v₀ = 0 := by
          refine pathOp_eq_zero_of_mem_ideal (y := [])
            (R := fun b y _ => {ρ | ∀ c c' s, webOk b c → IsPath (succStep webSucc) y c c' s →
              stateOp (foamLoc x) ρ (single s 1) = 0})
            stepsAllowed_webSucc (keepsEnds_foamLoc x) (fun _ _ _ _ h _ => h) ?_ hv₀
          refine Submodule.subset_span ⟨u, v, [], [], _, _, _, Or.inl fun c c' s hc hs => ?_, ?_,
            by simpa using prod_mem_cells hd, by simpa using prod_mem_cells he, rfl⟩
          · rw [ho] at hc
            exact stateOp_aeval_dot hc hs
          · rw [aeval_eq_sum_range]
            exact sum_mem fun r _ => Submodule.smul_mem _ _ (pow_mem_cells hD r)
        rw [aeval_eq_sum_range, hn, Finset.sum_range_succ, hlead, one_smul, map_add, map_sum,
          mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, map_add, LinearMap.add_apply, map_sum,
          LinearMap.sum_apply, Finset.sum_eq_zero fun r hr => ?_, zero_add] at key
        · exact key
        · rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, LinearMap.smul_apply,
            H _ ?_ _ (mul_mem_cells (mul_mem_cells (prod_mem_cells hd) (hW r))
              (prod_mem_cells he)) (hdeg' r), smul_zero]
          have := Finset.mem_range.1 hr
          omega
      · rw [map_zero, LinearMap.zero_apply]
    | zero => simp
    | add β β' _ _ ih ih' => rw [mul_add, map_add, map_add, LinearMap.add_apply, ih, ih', add_zero]
    | smul a β _ ih => rw [mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, ih, smul_zero]
  | zero => simp
  | add α α' _ _ ih ih' =>
    rw [add_mul, add_mul, map_add, map_add, LinearMap.add_apply, ih, ih', add_zero]
  | smul a α _ ih =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, ih, smul_zero]

/-- **The identity of `n`-labelled uprights in `nFoam•`**: if the closed foams of negative degree
on them vanish in `nFoam`, only the multiple zero of the identity vanishes in `nFoam•`. -/
theorem eq_zero_of_smul_one_mem_bulletIdeal [CharZero k] {s : ℕ}
    (H : ∀ d < 0, ∀ m ∈ foamCells k n (some (List.replicate s n)) [] [],
      m ∈ PreCell.homogeneousPart k FoamGen.degree d →
        m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
          (some (List.replicate s n)) [] [])
    {c : k} (hc : c • (1 : FoamCell k) ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some (List.replicate s n)) [] []) : c = 0 := by
  let x : Fin n → k := fun i => (i : ℕ)
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  let c₀ : List (Finset (Fin n)) := List.replicate s Finset.univ
  have hs₀ : IsPathState (succStep webSucc) webOk (some (List.replicate s n)) [] [c₀] :=
    ⟨c₀, c₀, ⟨_, rfl, by simp [Colours, c₀]⟩, rfl, rfl⟩
  have hv₀ : single [c₀] (1 : k) ∈
      supported k k {p | IsPathState (succStep webSucc) webOk (some (List.replicate s n)) [] p} :=
    single_mem_supported k 1 hs₀
  have key : ∀ m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
      (some (List.replicate s n)) [] [],
      stateOp (foamLoc x) (proj k FoamGen.degree 0 m) (single [c₀] 1) = 0 := fun m hm => by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨u, v, a, b, ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
      rcases hρR with (h | ⟨L, R, ho, rfl, rfl, rfl⟩) | h
      · exact stateOp_eq_zero_of_mem_ideal hx (proj_mem_ideal _
          (fun o y z r hr _ => (FoamHomogeneous.foamRel_homogeneous o y z r hr).imp fun _ hd =>
            hd.mem)
          (Submodule.subset_span ⟨u, v, a, b, ρ, α, β, Or.inl h, hρ, hα, hβ, rfl⟩) 0) hv₀
      · exact stateOp_proj_bulletRel hv₀ (fun d hd m hm hdeg =>
          stateOp_eq_zero_of_mem_ideal hx (H d hd m hm hdeg) hv₀) ho (by simpa using hα)
          (by simpa using hβ)
      · exact stateOp_eq_zero_of_mem_ideal hx (proj_mem_ideal _
          (fun o y z r hr _ => (FoamHomogeneous.foamRel_homogeneous o y z r hr).imp fun _ hd =>
            hd.mem)
          (Submodule.subset_span ⟨u, v, a, b, ρ, α, β, Or.inr h, hρ, hα, hβ, rfl⟩) 0) hv₀
    | zero => simp
    | add m m' _ _ ih ih' => rw [map_add, map_add, LinearMap.add_apply, ih, ih', add_zero]
    | smul a m _ ih => rw [map_smul, map_smul, LinearMap.smul_apply, ih, smul_zero]
  have h := key _ hc
  rw [map_smul, proj_of_mem one_mem_homogeneousPart, if_pos rfl, map_smul, LinearMap.smul_apply,
    stateOp_one, LinearMap.id_apply, smul_single, smul_eq_mul, mul_one] at h
  exact single_eq_zero.1 h

end FoamCat.SymModel
