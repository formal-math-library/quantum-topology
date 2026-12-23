/-
Relations and degrees under the foams of combinations of diagrams.
-/
import Canon.Lemmas.FoamCategories.Foamation.DiagramFoam
import Canon.Lemmas.FoamCategories.PresentedCoarser

/-!
# Relations and degrees of diagrams in foams

* `FoamCat.genFoam_exch`: exchanging the heights of two diagrams side by side keeps the foam.
* `FoamCat.genFoam_mem_ideal_of_le`: relations go to consequences of larger families.
* `FoamCat.genFoam_mem_ideal`: all relations go to relations when the given ones do at words
  through bounded weights.
* `FoamCat.genFoam_mem_homogeneousPart`: degrees are kept.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {G : Type*}
  {dom cod : G → List (Letter (Fin (m - 1)))} {reg : G → Fin m → ℤ} {img : G → FoamCell k}
  (hw : ∀ g mu, wordAct (act (glRoot m)) (dom g) mu = wordAct (act (glRoot m)) (cod g) mu)
  (himg : ∀ g, WordBounded n (dom g) (reg g) → WordBounded n (cod g) (reg g) →
    img g ∈ foamCells k n (weightLabels n (reg g)) (rungWord n (dom g) (reg g))
      (rungWord n (cod g) (reg g)))
  {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}

/-- The identity of a word through an unbounded weight is a relation. -/
theorem one_mem_ideal_of_not_bounded (h : ¬ WordBounded n x lam) :
    (1 : FoamCell k) ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
      (weightLabels n lam) (rungWord n x lam) (rungWord n x lam) :=
  mem_ideal_of_mem (by simp [foamRel, wordAct_rungWord_of_not h]) (one_mem_cells _ _)

include hw himg

/-- A combination of diagrams at a word through an unbounded weight goes to a relation. -/
theorem genFoam_mem_ideal_of_not_bounded {γ : PreCell k (Letter (Fin (m - 1))) G}
    (hγ : γ ∈ cells k (act (glRoot m)) reg dom cod lam x y)
    (h : ¬ WordBounded n x lam ∨ ¬ WordBounded n y lam) :
    genFoam n k dom cod img lam γ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (weightLabels n lam) (rungWord n x lam) (rungWord n y lam) := by
  rcases h with h | h
  · simpa using mul_mem_ideal_of_mem_cells (one_mem_ideal_of_not_bounded h)
      (genFoam_mem hw himg hγ)
  · simpa using mul_mem_ideal_of_mem_cells' (genFoam_mem hw himg hγ)
      (one_mem_ideal_of_not_bounded h)

/-- Exchanging the heights of two diagrams side by side goes to a relation. -/
theorem genFoam_exch {ρ : PreCell k (Letter (Fin (m - 1))) G}
    (hρ : ρ ∈ exch k (act (glRoot m)) reg dom cod lam x y) :
    genFoam n k dom cod img lam ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (weightLabels n lam) (rungWord n x lam) (rungWord n y lam) := by
  obtain ⟨p, g, q, g', r, hd₁, hd₂, rfl⟩ := hρ
  have hmem := sub_mem
    (prod_mem_cells (k := k) hd₁) (prod_mem_cells (k := k) hd₂)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmem
  by_cases hxy : WordBounded n x lam ∧ WordBounded n y lam
  swap; · exact genFoam_mem_ideal_of_not_bounded hw himg hmem (not_and_or.1 hxy)
  obtain ⟨h1, h2, rfl, h4, h5, -, h7⟩ := hd₁
  rw [isDiag_nil_iff] at h7
  dsimp only at h1 h2 h4 h5 h7 hxy ⊢
  subst h7
  set mu := wordAct (act (glRoot m)) (dom g' ++ r) lam with hmu
  have hmu' : wordAct (act (glRoot m)) (cod g' ++ r) lam = mu := by
    simp only [hmu, wordAct_append, ← h4, h5]
  have h1' : reg g = wordAct (act (glRoot m)) q mu := by
    simpa only [hmu, List.append_assoc, wordAct_append] using h1
  have hm : FreeAlgebra.ι k ([], g', r) ∈
      cells k (act (glRoot m)) reg dom cod lam (dom g' ++ r) (cod g' ++ r) :=
    ι_mem_cells ⟨h4, h5, by simp, rfl⟩
  have hn : FreeAlgebra.ι k (p, g, q) ∈
      cells k (act (glRoot m)) reg dom cod mu (p ++ dom g ++ q) (p ++ cod g ++ q) :=
    ι_mem_cells ⟨h1', h2, rfl, rfl⟩
  obtain ⟨hx, hy⟩ := hxy
  simp only [List.append_assoc] at hx hy
  have hv : WordBounded n (dom g' ++ r) lam :=
    ((Translation.good_append _ q).1 ((Translation.good_append _ (dom g)).1
      ((Translation.good_append _ p).1 hx).1).1).1
  have hv' : WordBounded n (cod g' ++ r) lam :=
    ((Translation.good_append _ q).1 ((Translation.good_append _ (cod g)).1
      ((Translation.good_append _ p).1 hy).1).1).1
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := hv.source
  have key := exchange_mem_ideal (R := foamRel k n) (genFoam_mem hw himg hm)
    ((wordAct_rungWord_of_bounded hv).symm ▸ genFoam_mem hw himg hn)
  have e₁ : ∀ w, WordBounded n w lam → wordAct (act (glRoot m)) w lam = mu →
      genFoam n k dom cod img lam (whisk k [] w (FreeAlgebra.ι k (p, g, q))) =
        whisk k [] (rungWord n w lam) (genFoam n k dom cod img mu (FreeAlgebra.ι k (p, g, q))) :=
    fun w hb hw' => by
      rw [genFoam_whisk hw hb (hw'.symm ▸ hn), hw']
      rfl
  have e₂ : ∀ w, genFoam n k dom cod img lam (whisk k w [] (FreeAlgebra.ι k ([], g', r))) =
      whisk k (rungWord n w mu) [] (genFoam n k dom cod img lam (FreeAlgebra.ι k ([], g', r))) :=
    fun w => by
      rw [genFoam_whisk hw hnil hm, List.append_nil]
      rfl
  rw [← e₁ _ hv hmu.symm, ← e₁ _ hv' hmu', ← e₂, ← e₂, ← map_mul, ← map_mul, ← map_sub,
    ← rungWord_append_of_eq n hmu.symm, ← rungWord_append_of_eq n hmu'] at key
  simpa only [whisk_ι, List.nil_append, List.append_nil, List.append_assoc] using key

/-- **Relations go to consequences** of a family of relations of foams that contains those of
`sl_n` when the given ones at words through bounded weights do. -/
theorem genFoam_mem_ideal_of_le
    {R : (Fin m → ℤ) → List (Letter (Fin (m - 1))) → List (Letter (Fin (m - 1))) →
      Set (PreCell k (Letter (Fin (m - 1))) G)}
    {R' : FoamRelations k} (hR' : ∀ o u v, foamRel k n o u v ⊆ R' o u v)
    (hR : ∀ mu x y ρ, WordBounded n x mu → WordBounded n y mu → ρ ∈ R mu x y →
      ρ ∈ cells k (act (glRoot m)) reg dom cod mu x y →
      genFoam n k dom cod img mu ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod R'
        (weightLabels n mu) (rungWord n x mu) (rungWord n y mu))
    {γ : PreCell k (Letter (Fin (m - 1))) G}
    (hγ : γ ∈ ideal k (act (glRoot m)) reg dom cod R lam x y) :
    genFoam n k dom cod img lam γ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      R' (weightLabels n lam) (rungWord n x lam) (rungWord n y lam) := by
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hγ
    have hwρ := whisk_mem_cells u v hρ
    rw [map_mul, map_mul]
    refine mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (genFoam_mem hw himg hα) ?_) (genFoam_mem hw himg hβ)
    by_cases h : WordBounded n (u ++ x' ++ v) lam ∧ WordBounded n (u ++ y' ++ v) lam
    swap
    · exact ideal_le_of_rel_subset hR' _ _ _
        (genFoam_mem_ideal_of_not_bounded hw himg hwρ (not_and_or.1 h))
    obtain ⟨hx, hy⟩ := h
    simp only [List.append_assoc] at hx hy
    obtain ⟨hv, hx⟩ := (Translation.good_append v x').1 ((Translation.good_append _ u).1 hx).1
    obtain ⟨-, hy⟩ := (Translation.good_append v y').1 ((Translation.good_append _ u).1 hy).1
    rw [genFoam_whisk hw hv hρ]
    set mu := wordAct (act (glRoot m)) v lam with hmu
    have hρ' : genFoam n k dom cod img mu ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom
        FoamGen.cod R' (wordAct (webAct n) (rungWord n v lam) (weightLabels n lam))
        (rungWord n x' mu) (rungWord n y' mu) := by
      rw [wordAct_rungWord_of_bounded hv, ← hmu]
      exact hρR.elim (fun h => hR mu x' y' ρ hx hy h hρ)
        (fun h => ideal_le_of_rel_subset hR' _ _ _ (genFoam_exch hw himg h))
    by_cases he : wordAct (act (glRoot m)) x' mu = wordAct (act (glRoot m)) y' mu
    · convert whisk_mem_ideal (rungWord n u (wordAct (act (glRoot m)) (x' ++ v) lam))
        (rungWord n v lam) hρ' using 1
      simp only [List.append_assoc, rungWord_append, wordAct_append, ← hmu, he]
    · rw [eq_zero_of_mem_cells_of_wordAct_ne hρ he, map_zero, map_zero]
      exact zero_mem _
  | zero => simp
  | add γ γ' _ _ ih ih' => simpa only [map_add] using add_mem ih ih'
  | smul c γ _ ih => simpa only [map_smul] using Submodule.smul_mem _ c ih

/-- **Relations go to relations** when the given ones at words through bounded weights do. -/
theorem genFoam_mem_ideal
    {R : (Fin m → ℤ) → List (Letter (Fin (m - 1))) → List (Letter (Fin (m - 1))) →
      Set (PreCell k (Letter (Fin (m - 1))) G)}
    (hR : ∀ mu x y ρ, WordBounded n x mu → WordBounded n y mu → ρ ∈ R mu x y →
      ρ ∈ cells k (act (glRoot m)) reg dom cod mu x y →
      FoamEq k n (weightLabels n mu) (rungWord n x mu) (rungWord n y mu)
        (genFoam n k dom cod img mu ρ) 0)
    {γ : PreCell k (Letter (Fin (m - 1))) G}
    (hγ : γ ∈ ideal k (act (glRoot m)) reg dom cod R lam x y) :
    genFoam n k dom cod img lam γ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (weightLabels n lam) (rungWord n x lam) (rungWord n y lam) :=
  genFoam_mem_ideal_of_le hw himg (fun _ _ _ => subset_rfl)
    (fun mu x y ρ hx hy h hρ => by simpa [FoamEq] using hR mu x y ρ hx hy h hρ) hγ

omit hw himg

/-- Foams of homogeneous combinations of diagrams are homogeneous. -/
theorem genFoam_mem_homogeneousPart {deg : G → ℤ}
    (hdeg : ∀ g, WordBounded n (dom g) (reg g) → WordBounded n (cod g) (reg g) →
      img g ∈ PreCell.homogeneousPart k FoamGen.degree (deg g))
    {γ : PreCell k (Letter (Fin (m - 1))) G} {d : ℤ}
    (hγ : γ ∈ cells k (act (glRoot m)) reg dom cod lam x y)
    (hd : γ ∈ PreCell.homogeneousPart k deg d) :
    genFoam n k dom cod img lam γ ∈ PreCell.homogeneousPart k FoamGen.degree d := by
  rw [show γ = proj k deg d γ by rw [proj_of_mem hd, if_pos rfl]]
  clear hd
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨l, hl, rfl⟩ := hγ
    rw [proj_of_mem (prod_mem_homogeneousPart l)]
    split_ifs with h
    swap; · simp
    subst h
    induction l generalizing x with
    | nil => simpa using one_mem_homogeneousPart (k := k) (gdeg := FoamGen.degree)
    | cons e l ih =>
      obtain ⟨h1, -, -, h4⟩ := hl
      simp only [List.map_cons, List.prod_cons, map_mul, genFoam_ι]
      refine mul_mem_homogeneousPart ?_ (ih h4)
      split_ifs with h
      · have hd := ((Translation.good_append _ _).1 h.1).2
        have hc := ((Translation.good_append _ _).1 h.2).2
        rw [← h1] at hd hc
        exact whisk_mem_homogeneousPart _ _ (hdeg _ hd hc)
      · exact zero_mem _
  | zero => simp
  | add γ γ' _ _ ih ih' => simpa only [map_add] using add_mem ih ih'
  | smul c γ _ ih => simpa only [map_smul] using Submodule.smul_mem _ c ih

end FoamCat
