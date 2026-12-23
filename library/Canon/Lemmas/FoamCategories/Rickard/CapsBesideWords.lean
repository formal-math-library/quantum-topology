/-
Caps and cups beside any words are not zero in the 2-category of `sl₂`.
-/
import Canon.Lemmas.FoamCategories.Rickard.SlTwoModel
import Canon.Lemmas.FoamCategories.Rickard.Diagrams

/-!
# Caps and cups beside any words

In the fixed-point model of `sl₂` a zigzag acts as the identity on the paths of a letter, so a
cup sends every label that is neither empty nor everything to a combination of paths that is not
zero, and a cap has, with every such label on its right, a path that it does not send to zero.
A path of any two words can be put around either, so with any words beside them no cup and no
cap is a relation (`FoamCat.SlTwoModel.capGen_notMem`, `FoamCat.SlTwoModel.cupGen_notMem`).
-/

open KacMoody CategoryTheory PresentedBicategory
open KacMoody.FixedPoint (okLabel stepLabel okLabel_step loc loc_mem exists_isChain)

namespace FoamCat.SlTwoModel

noncomputable section

/-- The operator of a diagram of `sl₂` with bubble parameters one in the fixed-point model. -/
def labelAction (N : ℕ) :
    PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)) →
      Module.End ℚ (List (Finset (Fin N)) →₀ ℚ) :=
  fun m => pathOp ℚ (loc fun i : Fin N => ((i : ℕ) : ℚ))
    (subst (imgUA ℚ root coroot fun _ _ => 1) m)

variable {N : ℕ} {lam : ℤ} {x y : List (Letter (Fin 1))}

/-- The operator of a span of diagrams sends paths to combinations of paths. -/
theorem labelAction_mem_paths {m : PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ))}
    (hm : m ∈ cells ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    {s : List (Finset (Fin N))} (hs : IsPath okLabel stepLabel lam x s) :
    labelAction N m (Finsupp.single s 1) ∈
      Finsupp.supported ℚ ℚ {s | IsPath okLabel stepLabel lam y s} :=
  pathOp_mem_paths okLabel_step (loc_mem _)
    (subst_mem_cells (imgUA_mem_cells ℚ root coroot fun _ _ => 1) hm)
    (Finsupp.single_mem_supported ℚ (1 : ℚ) hs)

/-- The operator of a relation vanishes on paths. -/
theorem labelAction_eq_zero {m : PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ))}
    (hm : m ∈ ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
        extendedRel ℚ root coroot (fun _ _ => 1) lam x y) lam x y)
    {s : List (Finset (Fin N))} (hs : IsPath okLabel stepLabel lam x s) :
    labelAction N m (Finsupp.single s 1) = 0 := by
  have ht : Function.Injective (fun i : Fin N => ((i : ℕ) : ℚ)) :=
    Nat.cast_injective.comp Fin.val_injective
  have hR := subst_imgUA_mem_rel_of_cartanDatum datum root coroot (fun _ _ => rfl) ℚ zeroQ
    (fun _ => rfl) (fun _ _ => by simp) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => 1) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => rfl)
    (fun _ _ => 1) (fun _ _ _ => by simp)
  refine pathOp_eq_zero_of_mem_ideal okLabel_step (loc_mem _) (fun b x y ρ hρ _ s' hs' => ?_)
    (subst_mem_ideal (imgUA_mem_cells ℚ root coroot fun _ _ => 1) hR hm)
    (Finsupp.single_mem_supported ℚ (1 : ℚ) hs)
  exact hρ.elim (fun h => FixedPoint.pathOp_coreRel ℚ ht b x y h s' hs')
    (fun h => FixedPoint.pathOp_invRel ℚ ht b x y h s' hs')

/-- A one-layer diagram with words around it acts inside the labels of the words. -/
theorem labelAction_gen_embed {u v : List (Letter (Fin 1))}
    {g : ℤ → Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)} {pre post : List (Finset (Fin N))}
    (hpre : pre.length = u.length) (hpost : post.length = v.length)
    (w : List (Finset (Fin N)) →₀ ℚ) :
    labelAction N (gen ℚ root lam u g v) (embed ℚ pre post w) =
      embed ℚ pre post (labelAction N (gen ℚ root (wordAct (act root) v lam) [] g []) w) := by
  have h := LinearMap.congr_fun (pathOp_whisk_comp_embed (k := ℚ)
    (loc fun i : Fin N => ((i : ℕ) : ℚ)) u v hpre hpost
    (subst (imgUA ℚ root coroot fun _ _ => 1) (gen ℚ root (wordAct (act root) v lam) [] g []))) w
  rw [← subst_whisk, whisk_gen, List.append_nil, List.nil_append] at h
  exact h

section Zigzag

variable (l : Letter (Fin 1)) {g g' : ℤ → Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)}
  (hg : ∀ μ : ℤ, gen ℚ root μ [] g [] ∈ cells ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) μ [] x)
  (hx : x ++ [l] = [l] ++ y)
  (hzig : ∀ μ : ℤ, gen ℚ root μ [] g [l] * gen ℚ root μ [l] g' [] - 1 ∈
    ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
        extendedRel ℚ root coroot (fun _ _ => 1) lam x y) μ [l] [l])

include hzig

/-- The first half of a zigzag does not send a label with a path of the letter to zero. -/
theorem cup_label_ne_zero {c d : Finset (Fin N)} (h : IsPath okLabel stepLabel lam [l] [c, d]) :
    labelAction N (gen ℚ root (act root l lam) [] g []) (Finsupp.single [c] 1) ≠ 0 := by
  intro h0
  have h1 := labelAction_eq_zero (hzig lam) h
  have e : Finsupp.single [c, d] (1 : ℚ) = embed ℚ [] [d] (Finsupp.single [c] 1) := by simp
  simp only [labelAction, map_sub, map_mul, map_one, pathOp_mul, pathOp_one, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at h1
  have h2 : labelAction N (gen ℚ root lam [] g [l]) (Finsupp.single [c, d] 1) = 0 := by
    rw [e, labelAction_gen_embed (by rfl) (by rfl), wordAct_cons, wordAct_nil, h0, map_zero]
  simp only [labelAction] at h2
  rw [h2, map_zero, zero_sub, neg_eq_zero, Finsupp.single_eq_zero] at h1
  exact one_ne_zero h1

include hg hx

/-- The second half of a zigzag has, with a label that a path of the letter ends in, a path that
it does not send to zero. -/
theorem exists_cap_path_ne_zero {c d : Finset (Fin N)}
    (h : IsPath okLabel stepLabel lam [l] [c, d]) :
    ∃ m, IsPath okLabel stepLabel lam y m ∧ m.getLast? = some d ∧
      labelAction N (gen ℚ root lam [] g' []) (Finsupp.single m 1) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := labelAction_eq_zero (hzig lam) h
  simp only [labelAction, map_sub, map_mul, map_one, pathOp_mul, pathOp_one, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at h1
  have hm : gen ℚ root lam [] g [l] ∈ cells ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [l] ([l] ++ y) := by
    rw [← hx]
    have h3 := whisk_right_mem_cells (a := lam) [l] rfl (hg (wordAct (act root) [l] lam))
    rwa [whisk_gen, List.nil_append, List.nil_append] at h3
  have h2 : labelAction N (gen ℚ root lam [l] g' [])
      (labelAction N (gen ℚ root lam [] g [l]) (Finsupp.single [c, d] 1)) = 0 := by
    have hs := labelAction_mem_paths hm h
    have hd : labelAction N (gen ℚ root lam [] g [l]) (Finsupp.single [c, d] 1) ∈
        Finsupp.supported ℚ ℚ {s | s.getLast? = some d} := by
      rw [show Finsupp.single [c, d] (1 : ℚ) = embed ℚ [] [d] (Finsupp.single [c] 1) by simp,
        labelAction_gen_embed (by rfl) (by rfl)]
      generalize labelAction N _ (Finsupp.single [c] 1) = w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | single t r =>
        rw [embed_single]
        exact Finsupp.single_mem_supported ℚ r (by simp)
    refine map_eq_zero_of_forall_single _ (fun s hs' => ?_) (v := labelAction N _ _)
      (show _ ∈ Finsupp.supported ℚ ℚ ({s | IsPath okLabel stepLabel lam ([l] ++ y) s} ∩
        {s | s.getLast? = some d}) by
          rw [Finsupp.supported_inter]; exact ⟨hs, hd⟩)
    obtain ⟨hp, hl⟩ := hs'
    rw [← List.append_nil ([l] ++ y)] at hp
    obtain ⟨pre, m, post, rfl, hpre, hpost, hm', -⟩ := IsPath.exists_context okLabel_step hp
    obtain rfl : post = [] := List.length_eq_zero_iff.1 hpost
    rw [List.append_nil] at hl ⊢
    obtain ⟨A, e, rfl⟩ := hm'.1.exists_concat
    rw [Set.mem_ofPred_eq, ← List.append_assoc, List.getLast?_concat] at hl
    obtain rfl : e = d := Option.some_injective _ hl
    rw [show Finsupp.single (pre ++ (A ++ [e])) (1 : ℚ) =
        embed ℚ pre [] (Finsupp.single (A ++ [e]) 1) by simp,
      labelAction_gen_embed hpre (by rfl), wordAct_nil, hall _ hm' (List.getLast?_concat ..),
      map_zero]
  simp only [labelAction] at h2
  rw [h2, zero_sub, neg_eq_zero, Finsupp.single_eq_zero] at h1
  exact one_ne_zero h1

end Zigzag

/-- The two zigzags of the cups and caps between blocks. -/
theorem zigzag_cupGen_capGen (e : ℤˣ) (μ : ℤ) :
    gen ℚ root μ [] (cupGen e 0) [(e, (0 : Fin 1))] *
        gen ℚ root μ [(e, (0 : Fin 1))] (capGen (-e) 0) [] - 1 ∈
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => 1) lam x y) μ [(e, 0)] [(e, 0)] := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · refine mem_ideal_of_mem (.inr (.inl ⟨0, rfl, rfl, ?_⟩)) (sub_mem (mul_mem_cells
      (gen_lunit_mem_cells μ [] 0 [(1, 0)]) ?_) (one_mem_cells _ _))
    · simp [cupGen, capGen]
    · simpa [cupGen, capGen] using gen_lcounit_mem_cells μ [((1 : ℤˣ), (0 : Fin 1))] 0 []
  · simpa [cupGen, capGen] using zigzag_mem_ideal' (α := root) (regEx := leftReg)
      (domEx := leftDom) (codEx := leftCod) zeroQ
      (fun _ _ _ => Set.subset_union_left) (R := fun lam x y => coreRel ℚ root zeroQ lam x y ∪
        extendedRel ℚ root coroot (fun _ _ => 1) lam x y) 0 μ [] []

/-- A label that is neither empty nor everything has a neighbour across any letter on its left,
and one on its right. -/
theorem exists_stepLabel (e : ℤˣ) {c : Finset (Fin N)} (h1 : 0 < c.card) (h2 : c.card < N) :
    (∃ c', stepLabel (e, (0 : Fin 1)) c' c) ∧ ∃ d, stepLabel (e, (0 : Fin 1)) c d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 h1
  obtain ⟨b, hb⟩ : ∃ b, b ∉ c := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ, Fintype.card_fin] at h2
    exact lt_irrefl _ h2
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact ⟨⟨_, (FixedPoint.stepLabel_E 0 _ _).2 ⟨b, hb, rfl⟩⟩, ⟨c.erase a,
      (FixedPoint.stepLabel_E 0 _ _).2 ⟨a, Finset.notMem_erase a c, (Finset.insert_erase ha).symm⟩⟩⟩
  · exact ⟨⟨c.erase a, (FixedPoint.stepLabel_F 0 _ _).2
      ⟨a, Finset.notMem_erase a c, (Finset.insert_erase ha).symm⟩⟩,
      ⟨_, (FixedPoint.stepLabel_F 0 _ _).2 ⟨b, hb, rfl⟩⟩⟩

/-- Two words with any base weight have, on enough points, paths on either side of a region, in
which the label of the region is neither empty nor everything and the label of any region of
the same weight starts a chain of the left word. -/
theorem exists_paths_around (lam : ℤ) (u v : List (Letter (Fin 1))) :
    ∃ (N : ℕ) (c : Finset (Fin N)) (post : List (Finset (Fin N))),
      0 < c.card ∧ c.card < N ∧ IsPath okLabel stepLabel lam v (c :: post) ∧
        ∀ e : Finset (Fin N), e.card = c.card →
          ∃ pre : List (Finset (Fin N)), pre.length = u.length ∧
            IsChain stepLabel u (pre ++ [e]) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, s₀ = u.length + v.length + 1 + lam.natAbs := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 2 * s₀ - lam := ⟨(2 * (s₀ : ℤ) - lam).toNat, by omega⟩
  have hle : s₀ ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨c, post, hc, hlast, hb1, hb2⟩ := exists_isChain v S (by omega)
    (by rw [Fintype.card_fin]; omega)
  refine ⟨N, c, post, by omega, by omega, ⟨hc, S, hlast, ?_⟩, fun e he => ?_⟩
  · simp only [okLabel, Fintype.card_fin, hS]
    omega
  · obtain ⟨c', s, hc', hlast', -, -⟩ := exists_isChain u e (by omega)
      (by rw [Fintype.card_fin]; omega)
    obtain ⟨A, d, hA⟩ := hc'.exists_concat
    rw [hA, List.getLast?_concat] at hlast'
    obtain rfl : d = e := Option.some_injective _ hlast'
    have hl := hc'.length_eq
    rw [hA] at hl hc'
    exact ⟨A, by simpa using hl, hc'⟩

/-- Writing the same labels around combinations of lists is injective. -/
theorem embed_injective {Λ : Type*} (pre post : List Λ) :
    Function.Injective (embed ℚ pre post) :=
  Finsupp.mapDomain_injective fun _ _ h =>
    List.append_cancel_left (List.append_cancel_right h)

/-- With bubble parameters one, no cup beside any words is a relation. -/
theorem cupGen_notMem_one (ε : ℤˣ) (lam : ℤ) (u v : List (Letter (Fin 1))) :
    gen ℚ root lam u (cupGen ε 0) v ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => 1) lam x y) lam (u ++ v)
          (u ++ [(ε, 0), (-ε, 0)] ++ v) := by
  intro h0
  obtain ⟨N, c, post, hc0, hcN, hv, hu⟩ := exists_paths_around lam u v
  obtain ⟨pre, hpre, hpc⟩ := hu c rfl
  obtain ⟨-, d, hd⟩ := exists_stepLabel ε hc0 hcN
  have hpost : post.length = v.length := by simpa using hv.1.length_eq
  obtain ⟨lam', hlam'⟩ : ∃ lam', lam' = 2 * (d.card : ℤ) - N := ⟨_, rfl⟩
  have hdok : okLabel lam' d := by simp [okLabel, hlam']
  have hμ : act root (ε, (0 : Fin 1)) lam' = wordAct (act root) v lam := by
    obtain ⟨S, hS, hok⟩ := hv.2
    have e1 := IsChain.ok_head okLabel_step hv.1 hS hok
    have e2 := okLabel_step _ _ _ _ hd hdok
    simp only [okLabel] at e1 e2
    exact e2.symm.trans e1
  have h2 := labelAction_eq_zero h0 (s := pre ++ [c] ++ post)
    ⟨isChain_append_iff.2 ⟨pre, c, post, by simp, hpc, hv.1⟩, by
      obtain ⟨S, hS, hok⟩ := hv.2
      exact ⟨S, by rw [List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; exact hS,
        hok⟩⟩
  rw [← embed_single, labelAction_gen_embed hpre hpost, ← hμ] at h2
  refine cup_label_ne_zero (g' := capGen (-ε) 0) (ε, 0) (zigzag_cupGen_capGen ε)
    (lam := lam') (c := c) (d := d) ⟨⟨c, d, [], rfl, hd, d, rfl⟩, d, rfl, hdok⟩
    (embed_injective pre post (h2.trans (map_zero _).symm))

/-- With bubble parameters one, no cap beside any words is a relation. -/
theorem capGen_notMem_one (ε : ℤˣ) (lam : ℤ) (u v : List (Letter (Fin 1))) :
    gen ℚ root lam u (capGen ε 0) v ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => 1) lam x y) lam
          (u ++ [(ε, 0), (-ε, 0)] ++ v) (u ++ v) := by
  intro h0
  obtain ⟨N, c, post, hc0, hcN, hv, hu⟩ := exists_paths_around lam u v
  obtain ⟨⟨c', hc'⟩, -⟩ := exists_stepLabel (-ε) hc0 hcN
  have hpost : post.length = v.length := by simpa using hv.1.length_eq
  obtain ⟨S, hS, hok⟩ := hv.2
  have hcok : okLabel (wordAct (act root) v lam) c :=
    IsChain.ok_head okLabel_step hv.1 hS hok
  obtain ⟨m, hm, hlast, hne⟩ := exists_cap_path_ne_zero (g := cupGen (-ε) 0)
    (g' := capGen ε 0) (x := [(-ε, 0), (ε, 0)]) (y := [(ε, 0), (-ε, 0)]) (-ε, 0)
    (fun μ => by simpa using gen_cupGen_mem_cells (k := ℚ) (α := root) μ (-ε) (0 : Fin 1) [] [])
    rfl (fun μ => by simpa using zigzag_cupGen_capGen (-ε) μ)
    (lam := wordAct (act root) v lam) (c := c') (d := c)
    ⟨⟨c', c, [], rfl, hc', c, rfl⟩, c, rfl, hcok⟩
  obtain ⟨A, e, rfl⟩ := hm.1.exists_concat
  rw [List.getLast?_concat] at hlast
  obtain rfl : e = c := Option.some_injective _ hlast
  obtain ⟨f, t, hft⟩ := hm.1.exists_cons
  have hf : f.card = e.card := by
    have h1 := IsChain.ok_head okLabel_step (hft ▸ hm.1) (hft ▸ List.getLast?_concat ..) hcok
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [okLabel, act] at h1 hcok <;> omega
  obtain ⟨pre, hpre, hpf⟩ := hu f hf
  have hch : IsChain stepLabel (u ++ [(ε, (0 : Fin 1)), (-ε, 0)] ++ v)
      (pre ++ (A ++ [e]) ++ post) := by
    rw [List.append_assoc u]
    refine isChain_append_iff.2 ⟨pre, f, t ++ post, by rw [hft]; simp, hpf, ?_⟩
    exact isChain_append_iff.2 ⟨A, e, post, by rw [← List.cons_append, ← hft]; simp, hm.1, hv.1⟩
  have h2 := labelAction_eq_zero h0 (s := pre ++ (A ++ [e]) ++ post) ⟨hch, S, by
    rw [show pre ++ (A ++ [e]) ++ post = (pre ++ A) ++ e :: post by simp,
      List.getLast?_append_of_ne_nil _ (by simp)]
    exact hS, hok⟩
  rw [← embed_single, labelAction_gen_embed hpre hpost] at h2
  exact hne (embed_injective pre post (h2.trans (map_zero _).symm))

/-- A multiple by a unit of a one-layer diagram outside the relations with bubble parameters one
keeps it outside those with bubble parameters `r`. -/
theorem notMem_of_notMem_one (r : ℚˣ) {lam : ℤ} {u v x y : List (Letter (Fin 1))}
    {g : ℤ → Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)}
    (h1 : gen ℚ root lam u g v ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => 1) lam x y) lam x y) :
    gen ℚ root lam u g v ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => r) lam x y) lam x y := by
  intro h0
  have h2 := (rescaling_bubbleScale (c := fun _ _ => r) (c' := fun _ _ => 1)
    (Fact.out (p := IsBubbleCompatible root coroot zeroQ fun _ _ => r))
    (Fact.out (p := IsBubbleCompatible root coroot zeroQ fun _ _ => 1))).rescale_mem_ideal h0
  rw [gen, rescale_ι] at h2
  have h3 := Submodule.smul_mem _ (bubbleScale (fun _ _ => r) (fun _ _ => 1)
    (g (wordAct (act root) v lam)))⁻¹.val h2
  rw [smul_smul, Units.inv_mul, one_smul] at h3
  exact h1 h3

/-- No cup beside any words is a relation. -/
theorem cupGen_notMem (r : ℚˣ) (ε : ℤˣ) (lam : ℤ) (u v : List (Letter (Fin 1))) :
    gen ℚ root lam u (cupGen ε 0) v ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => r) lam x y) lam (u ++ v)
          (u ++ [(ε, 0), (-ε, 0)] ++ v) :=
  notMem_of_notMem_one r (cupGen_notMem_one ε lam u v)

/-- No cap beside any words is a relation. -/
theorem capGen_notMem (r : ℚˣ) (ε : ℤˣ) (lam : ℤ) (u v : List (Letter (Fin 1))) :
    gen ℚ root lam u (capGen ε 0) v ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
          extendedRel ℚ root coroot (fun _ _ => r) lam x y) lam
          (u ++ [(ε, 0), (-ε, 0)] ++ v) (u ++ v) :=
  notMem_of_notMem_one r (capGen_notMem_one ε lam u v)

end

end FoamCat.SlTwoModel
