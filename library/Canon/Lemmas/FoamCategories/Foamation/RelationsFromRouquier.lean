/-
The relations of categorified gl_m in foams from those of Rouquier's 2-category.
-/
import Canon.Lemmas.FoamCategories.Foamation.Functor
import Canon.Lemmas.FoamCategories.Sl2.UIntoA

/-!
# The relations of categorified `gl_m` from those of Rouquier's 2-category

* `FoamCat.genFoam_subst`: foams of a substitution agree with those of the diagrams when they do
  on every generator.
* `FoamCat.respectsRelations_of_rouquier`: if foams for the generators of Rouquier's 2-category
  keep its relations and give back the foams of a foamation along Brundan's substitution, then
  the foams of the diagrams of categorified `gl_m` keep all its relations.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k]

section Substitution

variable {G : Type*} {dom cod : G → List (Letter (Fin (m - 1)))} {reg : G → Fin m → ℤ}
  {img : G → FoamCell k}
  (hw : ∀ g mu, wordAct (act (glRoot m)) (dom g) mu = wordAct (act (glRoot m)) (cod g) mu)
  (himg : ∀ g, WordBounded n (dom g) (reg g) → WordBounded n (cod g) (reg g) →
    img g ∈ foamCells k n (weightLabels n (reg g)) (rungWord n (dom g) (reg g))
      (rungWord n (cod g) (reg g)))
  {θ : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)) →
    PreCell k (Letter (Fin (m - 1))) G}
  (hθ : ∀ g, θ g ∈ cells k (act (glRoot m)) reg dom cod (g.reg leftReg) (g.dom leftDom)
    (g.cod leftCod))
  (hagree : ∀ g, WordBounded n (g.dom leftDom) (g.reg leftReg) →
    WordBounded n (g.cod leftCod) (g.reg leftReg) →
    FoamEq k n (weightLabels n (g.reg leftReg)) (rungWord n (g.dom leftDom) (g.reg leftReg))
      (rungWord n (g.cod leftCod) (g.reg leftReg))
      (genFoam n k dom cod img (g.reg leftReg) (θ g)) (generatorFoam k g))
include hw himg hθ hagree

/-- On one layer the foam of the substitution is that of the layer. -/
theorem genFoam_subst_ι {lam : Fin m → ℤ} (u v : List (Letter (Fin (m - 1))))
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (hr : g.reg leftReg = wordAct (act (glRoot m)) v lam) :
    FoamEq k n (weightLabels n lam) (rungWord n (u ++ g.dom leftDom ++ v) lam)
      (rungWord n (u ++ g.cod leftCod ++ v) lam)
      (genFoam n k dom cod img lam (subst θ (FreeAlgebra.ι k (u, g, v))))
      (diagramFoam n k lam (FreeAlgebra.ι k (u, g, v))) := by
  classical
  have hg : whisk k u v (θ g) ∈ cells k (act (glRoot m)) reg dom cod lam
      (u ++ g.dom leftDom ++ v) (u ++ g.cod leftCod ++ v) :=
    whisk_mem_cells u v (hr ▸ hθ g)
  by_cases h : WordBounded n (u ++ g.dom leftDom ++ v) lam ∧
      WordBounded n (u ++ g.cod leftCod ++ v) lam
  · obtain ⟨hd, hc⟩ := h
    simp only [List.append_assoc] at hd hc
    obtain ⟨hdv, -⟩ := (Translation.good_append _ u).1 hd
    obtain ⟨hcv, -⟩ := (Translation.good_append _ u).1 hc
    obtain ⟨hv, hd'⟩ := (Translation.good_append v _).1 hdv
    obtain ⟨-, hc'⟩ := (Translation.good_append v _).1 hcv
    rw [← hr] at hd' hc'
    rw [subst_ι, genFoam_whisk hw hv (hr ▸ hθ g), diagramFoam_ι, if_pos ⟨hdv, hcv⟩, ← hr]
    refine (hagree g hd' hc').whisk _ _ ?_ ?_ ?_
    · rw [wordAct_rungWord_of_bounded hv, hr]
    · simp only [List.append_assoc, rungWord_append, wordAct_append, hr]
    · simp only [List.append_assoc, rungWord_append, wordAct_append, hr, wordAct_dom_eq_cod]
  · rw [subst_ι]
    exact sub_mem (genFoam_mem_ideal_of_not_bounded hw himg hg (not_and_or.1 h))
      (genFoam_mem_ideal_of_not_bounded wordAct_dom_eq_cod foamationImage_mem
        (ι_mem_cells ⟨hr, (by simp only [wordAct_dom_eq_cod]), rfl, rfl⟩) (not_and_or.1 h))

/-- **The foams of a substitution are those of the diagrams.** -/
theorem genFoam_subst {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    (hγ : γ ∈ glCells k lam x y) :
    FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam)
      (genFoam n k dom cod img lam (subst θ γ)) (diagramFoam n k lam γ) := by
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨d, hd, rfl⟩ := hγ
    induction d generalizing x with
    | nil => simp [FoamEq.refl]
    | cons l d ih =>
      obtain ⟨hr, hl, rfl, hd⟩ := hd
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, map_mul]
      refine (genFoam_subst_ι hw himg hθ hagree l.1 l.2.2 l.2.1 hr).mul ?_ (ih hd) ?_
      · refine genFoam_mem hw himg ?_
        exact subst_mem_cells hθ (ι_mem_cells ⟨hr, hl, rfl, rfl⟩)
      · exact genFoam_mem hw himg (subst_mem_cells hθ (prod_mem_cells hd))
  | zero => simp [FoamEq.refl]
  | add γ δ _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | smul c γ _ ih => simpa only [map_smul] using ih.smul c

end Substitution

variable (m k) in
/-- The scalars of `gl_m` at exchanged nodes differ by exchanging the variables. -/
theorem glQ_rename_swap (i j : Fin (m - 1)) :
    glQ k m i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (glQ k m j i) := by
  by_cases h : i = j
  · subst h
    simp [glQ]
  by_cases ha : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · simp [glQ, h, Ne.symm h, ha, ha.symm, add_comm]
  · rw [not_or] at ha
    simp [glQ, h, Ne.symm h, ha.1, ha.2, glScalar]

/-- The further generators of Rouquier's 2-category keep the change of weight. -/
theorem wordAct_invDom_eq_invCod {h : Fin (m - 1) → (Fin m → ℤ) →+ ℤ}
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (InvGen h)) (lam : Fin m → ℤ) :
    wordAct (act (glRoot m)) (g.dom (invDom h)) lam =
      wordAct (act (glRoot m)) (g.cod (invCod h)) lam := by
  rcases g with _ | _ | _ | _ | ⟨_, _, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;>
    (simp [Gen.dom, Gen.cod, invDom, invCod, act, wordAct_cons, wordAct_nil]; try abel)

/-- **Categorified `gl_m` keeps its relations in foams if Rouquier's 2-category does.** -/
theorem respectsRelations_of_rouquier
    {img : Gen (Fin (m - 1)) (Fin m → ℤ)
      (InvGen (QuantumGroup.ReductiveDatum.gl m).coroot) → FoamCell k}
    (himg : ∀ g, WordBounded n (g.dom (invDom _)) (g.reg (invReg _)) →
      WordBounded n (g.cod (invCod _)) (g.reg (invReg _)) →
      img g ∈ foamCells k n (weightLabels n (g.reg (invReg _)))
        (rungWord n (g.dom (invDom _)) (g.reg (invReg _)))
        (rungWord n (g.cod (invCod _)) (g.reg (invReg _))))
    (hR : ∀ mu x y ρ, WordBounded n x mu → WordBounded n y mu →
      ρ ∈ coreRel k (glRoot m) (glQ k m) mu x y ∪
        invRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot mu x y →
      ρ ∈ cells k (act (glRoot m)) (Gen.reg (invReg _)) (Gen.dom (invDom _)) (Gen.cod (invCod _))
        mu x y →
      FoamEq k n (weightLabels n mu) (rungWord n x mu) (rungWord n y mu)
        (genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) img mu ρ) 0)
    (hagree : ∀ g, WordBounded n (g.dom leftDom) (g.reg leftReg) →
      WordBounded n (g.cod leftCod) (g.reg leftReg) →
      FoamEq k n (weightLabels n (g.reg leftReg)) (rungWord n (g.dom leftDom) (g.reg leftReg))
        (rungWord n (g.cod leftCod) (g.reg leftReg))
        (genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) img (g.reg leftReg)
          (imgUA k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) g))
        (generatorFoam k g)) :
    RespectsRelations k n m := by
  intro mu x y ρ _ _ hρ hρc
  have hA := subst_imgUA_mem_A_rel (QuantumGroup.glCartan m)
    (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (Q := glQ k m)
    (fun i => by simp [glQ]) (glQ_rename_swap m k) (glQ_isWeightedHomogeneous k) (glScalar k m)
    (fun _ _ hij => coeff_glQ k hij) (fun i => by simp [glScalar]) (glBubble k m)
    (glBubble_add_root k) mu x y ρ hρ hρc
  refine (genFoam_subst wordAct_invDom_eq_invCod himg
    (imgUA_mem_cells k (glRoot m) _ (glBubble k m)) hagree hρc).symm.trans ?_
  have e := genFoam_mem_ideal wordAct_invDom_eq_invCod himg hR hA
  simpa [FoamEq] using e

end FoamCat
