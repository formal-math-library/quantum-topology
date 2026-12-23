/-
Values of foams modulo n dots at roots of unity.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FurtherTheory.Foam.IdentityEnd
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.Foamation.Images
import Canon.Lemmas.FoamCategories.SymModel.Sound

/-!
# Values at roots of unity modulo `n` dots

With the `n`-th roots of unity for pigments `n` dots on a `1`-facet act by one. In a consequence of
degree `2 * n` what is left of it is a foam of degree `0` between identity webs, hence a scalar: the
value is the same at all colours of a facet.

* `FoamCat.SymModel.stateOp_proj_dots`: the `n` dots may be dropped.
* `FoamCat.SymModel.exists_value_of_mem_bulletIdeal`: the value does not depend on the colours.
-/

universe u

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {K : Type u} [Field K] {n : ℕ} {x : Fin n → K}

/-- With `n`-th roots of unity for pigments `n` dots on a `1`-facet act by one. -/
theorem stateOp_proj_dots (hn : ∀ i, x i ^ n = 1) {o : Option (List ℕ)}
    {v₀ : List (List (Finset (Fin n))) →₀ K}
    (hv₀ : v₀ ∈ supported K K {s | IsPathState (succStep webSucc) webOk o [] s})
    {u v : List WebStep} {L R : List ℕ}
    (ho : wordAct (webAct n) v o = some (eraseZeros (L ++ [1] ++ R))) {α β : FoamCell K}
    (hα : α ∈ foamCells K n o [] (u ++ v)) (hβ : β ∈ foamCells K n o (u ++ v) []) :
    stateOp (foamLoc x) (proj K FoamGen.degree (2 * n)
      (α * whisk K u v (pieceCell K L (.dot 1 0) R ^ n) * β)) v₀ =
      stateOp (foamLoc x) (proj K FoamGen.degree 0 (α * β)) v₀ := by
  have hD : pieceCell K L (.dot 1 0) R ∈ foamCells K n (wordAct (webAct n) v o) [] [] :=
    ho.symm ▸ pieceCell_dot_mem L 1 0 R
  have hdeg : whisk K u v (pieceCell K L (.dot 1 0) R ^ n) ∈
      PreCell.homogeneousPart K FoamGen.degree (2 * n) :=
    (FoamHomogeneous.isDeg_whisk u v (FoamHomogeneous.of_eq
      (FoamHomogeneous.isDeg_pow (FoamHomogeneous.isDeg_pieceCell L (.dot 1 0) R) n)
      (by simp [FoamGen.degree, mul_comm]))).mem
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨d, hd, rfl⟩ := hα
    induction hβ using Submodule.span_induction with
    | mem β hβ =>
      obtain ⟨e, he, rfl⟩ := hβ
      have hd' := prod_mem_homogeneousPart (k := K) (gdeg := FoamGen.degree) d
      have he' := prod_mem_homogeneousPart (k := K) (gdeg := FoamGen.degree) e
      rw [proj_of_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart hd' hdeg) he'),
        proj_of_mem (mul_mem_homogeneousPart hd' he')]
      have key : stateOp (foamLoc x) ((d.map (FreeAlgebra.ι K)).prod *
          whisk K u v (pieceCell K L (.dot 1 0) R ^ n - 1) * (e.map (FreeAlgebra.ι K)).prod) v₀ =
            0 := by
        refine pathOp_eq_zero_of_mem_ideal (y := [])
          (R := fun b y _ => {ρ | ∀ c c' s, webOk b c → IsPath (succStep webSucc) y c c' s →
            stateOp (foamLoc x) ρ (single s 1) = 0})
          stepsAllowed_webSucc (keepsEnds_foamLoc x) (fun _ _ _ _ h _ => h) ?_ hv₀
        refine Submodule.subset_span ⟨u, v, [], [], _, _, _, Or.inl fun c c' s hc hs => ?_,
          sub_mem (pow_mem_cells hD n) (one_mem_cells _ _),
          by simpa using prod_mem_cells hd, by simpa using prod_mem_cells he, rfl⟩
        rw [ho] at hc
        obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
        obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hM
        obtain ⟨-, rfl⟩ := hs
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
        have h := stateOp_dot x (R := R) (CR := CR) hL hS (0 : Fin 1)
        rw [show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl, elemOn_singleton] at h
        rw [map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply, sub_eq_zero]
        exact (stateOp_pow_eq_smul x _ _ h n).trans (by rw [hn, one_smul]; rfl)
      rw [map_sub, map_one, mul_sub, sub_mul, mul_one, map_sub, LinearMap.sub_apply,
        sub_eq_zero] at key
      split_ifs with h₁ h₂ h₂
      · exact key
      · omega
      · omega
      · rfl
    | zero => simp
    | add β β' _ _ ih ih' =>
      rw [mul_add, mul_add, map_add, map_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, ih, ih']
    | smul a β _ ih =>
      rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, ih]
  | zero => simp
  | add α α' _ _ ih ih' =>
    rw [add_mul, add_mul, add_mul, map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ih, ih']
  | smul a α _ ih =>
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, ih]

/-- With `n`-th roots of unity for pigments the value in degree `2 * n` of a consequence of the
relations of `nFoam•` on an `a`-facet does not depend on its colours. -/
theorem exists_value_of_mem_bulletIdeal {a : ℕ} (ha : 0 < a ∧ a ≤ n) (hx : Function.Injective x)
    (hn : ∀ i, x i ^ n = 1) {m : FoamCell K}
    (hm : m ∈ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel K n)
      (some [a]) [] []) :
    ∃ c : K, ∀ S : Finset (Fin n), S.card = a →
      stateOp (foamLoc x) (proj K FoamGen.degree (2 * n) m) (single (pathOf [[] ++ [S] ++ []]) 1) =
        c • single (pathOf [[] ++ [S] ++ []]) (1 : K) := by
  have hv (S : Finset (Fin n)) (hS : S.card = a) : single (pathOf [[] ++ [S] ++ []]) (1 : K) ∈
      supported K K {s | IsPathState (succStep webSucc) webOk (some [a]) [] s} :=
    single_mem_supported K 1 ⟨_, _, ⟨[a], rfl, by
      have : S.Nonempty := Finset.card_pos.1 (hS ▸ ha.1)
      simp [Colours, visible, hS, this.ne_empty]⟩, rfl, rfl⟩
  have hR (m : FoamCell K) (hm : m ∈ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel K n) (some [a]) [] []) (S : Finset (Fin n)) (hS : S.card = a) :
      stateOp (foamLoc x) (proj K FoamGen.degree (2 * n) m) (single (pathOf [[] ++ [S] ++ []]) 1) =
        (0 : K) • single (pathOf [[] ++ [S] ++ []]) (1 : K) := by
    rw [zero_smul]
    exact stateOp_eq_zero_of_mem_ideal hx (proj_mem_ideal _ (fun o y z r hr _ =>
      (FoamHomogeneous.foamRel_homogeneous o y z r hr).imp fun _ hd => hd.mem) hm _) (hv S hS)
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, y, z, ρ, α, β, (h | ⟨L, R, ho, rfl, rfl, rfl⟩) | h, hρ, hα, hβ, rfl⟩ := hm
    · exact ⟨0, hR _ (Submodule.subset_span ⟨u, v, y, z, ρ, α, β, Or.inl h, hρ, hα, hβ, rfl⟩)⟩
    · rw [List.append_nil] at hα hβ
      obtain ⟨c, hc, -⟩ := FurtherTheory.exists_closed_scalar_of_degree_le_zero (n := n)
        (l := [a]) (by simpa using ha) le_rfl
        (proj_mem_cells (gdeg := FoamGen.degree) (mul_mem_cells hα hβ) 0)
        (proj_mem_homogeneousPart (mul_mem_cells hα hβ) 0)
      refine ⟨c, fun S hS => ?_⟩
      have e := stateOp_eq_zero_of_mem_ideal hx hc (hv S hS)
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, stateOp_one,
        LinearMap.id_apply, sub_eq_zero] at e
      rw [stateOp_proj_dots hn (hv S hS) ho hα hβ, e]
    · exact ⟨0, hR _ (Submodule.subset_span ⟨u, v, y, z, ρ, α, β, Or.inr h, hρ, hα, hβ, rfl⟩)⟩
  | zero => exact ⟨0, by simp⟩
  | add m m' _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨c + c', fun S hS => by
      rw [map_add, map_add, LinearMap.add_apply, hc S hS, hc' S hS, add_smul]⟩
  | smul r m _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨r * c, fun S hS => by
      rw [map_smul, map_smul, LinearMap.smul_apply, hc S hS, smul_smul]⟩

end FoamCat.SymModel
