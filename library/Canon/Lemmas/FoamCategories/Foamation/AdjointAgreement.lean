/-
The second adjunction along Brundan's substitution, in foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.LeftAdjoint
import Canon.Lemmas.FoamCategories.Foamation.RelationsCore
import Canon.Lemmas.FoamCategories.Foamation.RelationsFromRouquier

/-!
# The left cup and cap in Rouquier's 2-category and in foams

Let foams of the generators of Rouquier's 2-category keep its relations. The cups and caps
`KacMoody.imgUA` then give adjunctions of rungs in foams. Since an adjunction determines one of
unit and counit from the other, they are the foams of a foamation at every weight as soon as
that holds for the cups with `⟨h_i, λ⟩ > 0` and the caps with `⟨h_i, λ⟩ < 0`.

* `FoamCat.IsWebAdjoint.smul`, `FoamCat.IsWebAdjoint.congr`: rescaled and equal adjunctions.
* `FoamCat.isWebAdjoint_imgUA`: the adjunction.
* `FoamCat.imgUA_lunit_agrees`, `FoamCat.imgUA_lcounit_agrees`: agreement at every weight.
* `FoamCat.respectsRelations_of_positive`: the relations of categorified `gl_m` hold in foams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k]

/-- An adjunction with unit and counit rescaled by inverse scalars. -/
theorem IsWebAdjoint.smul {o o' : Option (List ℕ)} {S M : List WebStep} {η ε : FoamCell k}
    (h : IsWebAdjoint k n o o' S M η ε) {c c' : k} (hc : c * c' = 1) :
    IsWebAdjoint k n o o' S M (c • η) (c' • ε) where
  act_left := h.act_left
  act_right := h.act_right
  unit_mem := Submodule.smul_mem _ _ h.unit_mem
  counit_mem := Submodule.smul_mem _ _ h.counit_mem
  zigzag_left := by
    simpa [map_smul, smul_mul_smul_comm, smul_smul, mul_comm c' c, hc] using h.zigzag_left
  zigzag_right := by
    simpa [map_smul, smul_mul_smul_comm, smul_smul, mul_comm c' c, hc] using h.zigzag_right

/-- An adjunction with an equal unit and an equal counit. -/
theorem IsWebAdjoint.congr {o o' : Option (List ℕ)} {S M : List WebStep}
    {η η' ε ε' : FoamCell k} (h : IsWebAdjoint k n o o' S M η ε)
    (hη : FoamEq k n o [] (M ++ S) η η') (hε : FoamEq k n o' (S ++ M) [] ε ε') :
    IsWebAdjoint k n o o' S M η' ε' where
  act_left := h.act_left
  act_right := h.act_right
  unit_mem := hη.mem_cells h.unit_mem
  counit_mem := hε.mem_cells h.counit_mem
  zigzag_left := by
    refine (FoamEq.mul (y := S ++ M ++ S) ?_ ?_ ?_ ?_).trans h.zigzag_left
    · exact hη.symm.whisk S [] rfl (X := S) (Y := S ++ M ++ S) (by simp) (by simp)
    · exact whisk_mem S [] (hη.mem_cells h.unit_mem) rfl (by simp) (by simp)
    · exact hε.symm.whisk [] S h.act_left (X := S ++ M ++ S) (Y := S) (by simp) (by simp)
    · exact whisk_mem [] S (hε.mem_cells h.counit_mem) h.act_left (by simp) (by simp)
  zigzag_right := by
    refine (FoamEq.mul (y := M ++ S ++ M) ?_ ?_ ?_ ?_).trans h.zigzag_right
    · exact hη.symm.whisk [] M h.act_right (X := M) (Y := M ++ S ++ M) (by simp) (by simp)
    · exact whisk_mem [] M (hη.mem_cells h.unit_mem) h.act_right (by simp) (by simp)
    · exact hε.symm.whisk M [] rfl (X := M ++ S ++ M) (Y := M) (by simp) (by simp)
    · exact whisk_mem M [] (hε.mem_cells h.counit_mem) rfl (by simp) (by simp)

/-- The two signs of a weight and the weight below it along the same colour have product one. -/
theorem glBubble_mul_glBubble_add_root (lam : Fin m → ℤ) (i : Fin (m - 1)) :
    (glBubble k m (lam + (QuantumGroup.ReductiveDatum.gl m).root i) i : k) *
      (glBubble k m lam i : k) = 1 := by
  rw [glBubble_add_root, show glScalar k m i i = 1 by simp [glScalar], one_mul, ← Units.val_mul,
    glBubble, ← mul_zpow]
  simp

section Rouquier

variable {img : Gen (Fin (m - 1)) (Fin m → ℤ)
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

variable (n) in
/-- The foam of the image of a generator of categorified `gl_m` in Rouquier's 2-category. -/
abbrev imgUAFoam (img : Gen (Fin (m - 1)) (Fin m → ℤ)
      (InvGen (QuantumGroup.ReductiveDatum.gl m).coroot) → FoamCell k)
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) : FoamCell k :=
  genFoam n k (Gen.dom (invDom (QuantumGroup.ReductiveDatum.gl m).coroot))
    (Gen.cod (invCod (QuantumGroup.ReductiveDatum.gl m).coroot)) img (Gen.reg leftReg g)
    (imgUA k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) g)

include himg hR in
/-- A relation of categorified `gl_m` between words through bounded weights vanishes in foams
along the substitution. -/
theorem genFoam_subst_eq_zero {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {ρ : GlCell k m}
    (hρ : ρ ∈ coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y)
    (hρc : ρ ∈ glCells k lam x y) :
    FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam)
      (genFoam n k (Gen.dom (invDom (QuantumGroup.ReductiveDatum.gl m).coroot))
        (Gen.cod (invCod (QuantumGroup.ReductiveDatum.gl m).coroot)) img lam
        (subst (imgUA k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m))
          ρ)) 0 := by
  have hA := subst_imgUA_mem_A_rel (QuantumGroup.glCartan m)
    (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (Q := glQ k m)
    (fun i => by simp [glQ]) (glQ_rename_swap m k) (glQ_isWeightedHomogeneous k) (glScalar k m)
    (fun _ _ hij => coeff_glQ k hij) (fun i => by simp [glScalar]) (glBubble k m)
    (glBubble_add_root k) lam x y ρ hρ hρc
  simpa [FoamEq] using genFoam_mem_ideal wordAct_invDom_eq_invCod himg hR hA

include himg hR in
/-- Brundan's left cup and cap give an adjunction of rungs in foams. -/
theorem isWebAdjoint_imgUA {mu : Fin m → ℤ} (i : Fin (m - 1))
    (hμ : IsBounded n mu) (hν : IsBounded n (act (glRoot m) (1, i) mu)) :
    IsWebAdjoint k n (weightLabels n (act (glRoot m) (1, i) mu)) (weightLabels n mu)
      (rungWord n [(-1, i)] (act (glRoot m) (1, i) mu)) (rungWord n [(1, i)] mu)
      (imgUAFoam n img (Gen.lunit i (act (glRoot m) (1, i) mu)))
      (imgUAFoam n img (Gen.lcounit i mu)) := by
  set nu := act (glRoot m) (1, i) mu with hnu
  have hback : act (glRoot m) (-1, i) nu = mu := (act_neg_act mu).1
  have hE : WordBounded n [((1 : ℤˣ), i)] mu := ⟨hμ, hν⟩
  have hF : WordBounded n [((-1 : ℤˣ), i)] nu :=
    ⟨hν, by simpa [wordAct_nil, hback] using hμ⟩
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) nu := hν
  have hnil' : WordBounded n ([] : List (Letter (Fin (m - 1)))) mu := hμ
  have hθ := imgUA_mem_cells k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m)
  have mP := genFoam_mem wordAct_invDom_eq_invCod himg (n := n) (hθ (Gen.lunit i nu))
  have mQ := genFoam_mem wordAct_invDom_eq_invCod himg (n := n) (hθ (Gen.lcounit i mu))
  simp only [Gen.lunit, Gen.lcounit, Gen.extra, Gen.dom, Gen.cod, Gen.reg, leftDom, leftCod,
    leftReg, rungWord_nil] at mP mQ
  rw [rungWord_cons _ [_], wordAct_cons, wordAct_nil] at mP mQ
  rw [hback] at mP
  simp only [← hnu] at mQ
  -- the two layers of each zigzag
  have layer : ∀ (base : Fin m → ℤ) (u v : List (Letter (Fin (m - 1))))
      (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))),
      WordBounded n v base → g.reg leftReg = wordAct (act (glRoot m)) v base →
      genFoam n k (Gen.dom (invDom (QuantumGroup.ReductiveDatum.gl m).coroot))
          (Gen.cod (invCod (QuantumGroup.ReductiveDatum.gl m).coroot)) img base
          (subst (imgUA k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m))
            (FreeAlgebra.ι k (u, g, v))) =
        whisk k (rungWord n u (wordAct (act (glRoot m)) (g.dom leftDom ++ v) base))
          (rungWord n v base) (imgUAFoam n img g) := by
    intro base u v g hv hr
    rw [subst_ι, genFoam_whisk wordAct_invDom_eq_invCod hv (hr ▸ hθ g), ← hr]
  refine ⟨?_, ?_, mP, mQ, ?_, ?_⟩
  · simpa [wordAct_cons, wordAct_nil, hback] using wordAct_rungWord_of_bounded hF
  · simpa [wordAct_cons, wordAct_nil, hnu] using wordAct_rungWord_of_bounded hE
  · have e := genFoam_subst_eq_zero himg hR (lam := nu) (x := [(-1, i)]) (y := [(-1, i)])
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
      (sub_mem (mul_mem_cells
        (ι_mem_cells ⟨rfl, wordAct_dom_eq_cod _ _, rfl, rfl⟩)
        (ι_mem_cells ⟨by simp [Gen.lcounit, Gen.extra, Gen.reg, leftReg],
          wordAct_dom_eq_cod _ _, rfl, rfl⟩)) (one_mem_cells _ _))
    rw [map_sub, map_mul, map_one, gen, gen, map_sub, map_mul, map_one,
      layer nu [(-1, i)] [] _ hnil (by simp [Gen.lunit, Gen.extra, Gen.reg, leftReg]),
      layer nu [] [(-1, i)] _ hF (by simp [Gen.lcounit, Gen.extra, Gen.reg, leftReg])] at e
    simpa [FoamEq, Gen.lunit, Gen.lcounit, Gen.extra, Gen.dom, Gen.reg, leftDom, leftReg,
      wordAct_cons, wordAct_nil, rungWord_nil, hback] using e
  · have e := genFoam_subst_eq_zero himg hR (lam := mu) (x := [(1, i)]) (y := [(1, i)])
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
      (sub_mem (mul_mem_cells
        (ι_mem_cells ⟨rfl, wordAct_dom_eq_cod _ _, rfl, rfl⟩)
        (ι_mem_cells ⟨by simp [Gen.lcounit, Gen.extra, Gen.reg, leftReg],
          wordAct_dom_eq_cod _ _, rfl, rfl⟩)) (one_mem_cells _ _))
    rw [map_sub, map_mul, map_one, gen, gen, map_sub, map_mul, map_one,
      layer mu [] [(1, i)] _ hE (by simp [Gen.lunit, Gen.extra, Gen.reg, leftReg]),
      layer mu [(1, i)] [] _ hnil' (by simp [Gen.lcounit, Gen.extra, Gen.reg, leftReg])] at e
    simpa [FoamEq, Gen.lunit, Gen.lcounit, Gen.extra, Gen.dom, Gen.reg, leftDom, leftReg,
      wordAct_cons, wordAct_nil, rungWord_nil, hnu] using e

/-- The foams of the left cup and cap of a foamation are adjoint. -/
theorem isWebAdjoint_foamationImage {mu : Fin m → ℤ} (i : Fin (m - 1))
    (hμ : IsBounded n mu) (hν : IsBounded n (act (glRoot m) (1, i) mu)) :
    IsWebAdjoint k n (weightLabels n (act (glRoot m) (1, i) mu)) (weightLabels n mu)
      (rungWord n [(-1, i)] (act (glRoot m) (1, i) mu)) (rungWord n [(1, i)] mu)
      (generatorFoam k (Gen.lunit i (act (glRoot m) (1, i) mu)))
      (generatorFoam k (Gen.lcounit i mu)) := by
  obtain ⟨L, a, b, R, hd, hL, ha, hb⟩ := exists_cut i hμ hν
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd hμ hν
  obtain ⟨w₂, -⟩ := rungWord_of_cut_neg (n := n) hL d₁ hν (by rwa [(act_neg_act mu).1])
  rw [(capEFImage_of_cut k hL d₁).2, (cupFEImage_of_cut k hL hd).2, w₁, w₂, weightLabels,
    weightLabels, if_pos hν, if_pos hμ, hd, d₁]
  have h := (isWebAdjoint_rung_left (k := k) L a b R ha hb).smul
    (glBubble_mul_glBubble_add_root (k := k) mu i)
  have e : act (glRoot m) (1, i) mu = mu + (QuantumGroup.ReductiveDatum.gl m).root i := by
    simp [act]
  rw [e]
  simpa using h

include himg hR
variable (hpos : ∀ i lam, 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i lam →
    WordBounded n [((1 : ℤˣ), i), (-1, i)] lam →
    FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
      (imgUAFoam n img (Gen.lunit i lam)) (generatorFoam k (Gen.lunit i lam)))
  (hneg : ∀ i lam, (QuantumGroup.ReductiveDatum.gl m).coroot i lam < 0 →
    WordBounded n [((-1 : ℤˣ), i), (1, i)] lam →
    FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
      (imgUAFoam n img (Gen.lcounit i lam)) (generatorFoam k (Gen.lcounit i lam)))

include hpos hneg

/-- Brundan's left cup has the foam of a foamation at every weight. -/
theorem imgUA_lunit_agrees
    (i : Fin (m - 1)) (lam : Fin m → ℤ) (h : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam) :
    FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
      (imgUAFoam n img (Gen.lunit i lam)) (generatorFoam k (Gen.lunit i lam)) := by
  by_cases hd : 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i lam
  · exact hpos i lam hd h
  obtain ⟨mu, rfl⟩ : ∃ mu, act (glRoot m) (1, i) mu = lam :=
    ⟨act (glRoot m) (-1, i) lam, (act_neg_act lam).2⟩
  have hback : act (glRoot m) (-1, i) (act (glRoot m) (1, i) mu) = mu := (act_neg_act mu).1
  have hμ : IsBounded n mu := by simpa [wordAct_nil, hback] using h.1.2
  have hν : IsBounded n (act (glRoot m) (1, i) mu) := h.source
  have hd' : (QuantumGroup.ReductiveDatum.gl m).coroot i mu < 0 := by
    have e : (QuantumGroup.ReductiveDatum.gl m).coroot i (act (glRoot m) (1, i) mu) =
        (QuantumGroup.ReductiveDatum.gl m).coroot i mu + 2 := by
      rw [show act (glRoot m) (1, i) mu = mu + (QuantumGroup.ReductiveDatum.gl m).root i by
        simp [act], map_add, (QuantumGroup.ReductiveDatum.gl m).coroot_root i i,
        QuantumGroup.CartanDatum.cartan_diag]
    omega
  have hε := hneg i mu hd'
    ⟨⟨hμ, by simpa [wordAct_nil] using hν⟩, by simpa [wordAct_cons, wordAct_nil, hback] using hμ⟩
  rw [rungWord_cons _ [_], wordAct_cons, wordAct_nil] at hε
  have hP := isWebAdjoint_imgUA himg hR i hμ hν
  have hP' := hP.congr (FoamEq.refl _) hε
  have e := hP'.unit_unique (isWebAdjoint_foamationImage (k := k) i hμ hν)
  rw [rungWord_cons _ [_], wordAct_cons, wordAct_nil, hback]
  exact e

/-- Brundan's left cap has the foam of a foamation at every weight. -/
theorem imgUA_lcounit_agrees
    (i : Fin (m - 1)) (lam : Fin m → ℤ) (h : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
      (imgUAFoam n img (Gen.lcounit i lam)) (generatorFoam k (Gen.lcounit i lam)) := by
  by_cases hd : (QuantumGroup.ReductiveDatum.gl m).coroot i lam < 0
  · exact hneg i lam hd h
  have hμ : IsBounded n lam := h.source
  have hν : IsBounded n (act (glRoot m) (1, i) lam) := by simpa [wordAct_nil] using h.1.2
  have hd' : 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i (act (glRoot m) (1, i) lam) := by
    rw [show act (glRoot m) (1, i) lam = lam + (QuantumGroup.ReductiveDatum.gl m).root i by
      simp [act], map_add, (QuantumGroup.ReductiveDatum.gl m).coroot_root i i,
      QuantumGroup.CartanDatum.cartan_diag]
    omega
  have hη := hpos i (act (glRoot m) (1, i) lam) hd'
    ⟨⟨hν, by simpa [wordAct_nil, (act_neg_act lam).1] using hμ⟩,
      by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).1] using hν⟩
  rw [rungWord_cons _ [_], wordAct_cons, wordAct_nil, (act_neg_act lam).1] at hη
  have hP := isWebAdjoint_imgUA himg hR i hμ hν
  have hP' := hP.congr hη (FoamEq.refl _)
  have e := hP'.counit_unique (isWebAdjoint_foamationImage (k := k) i hμ hν)
  rw [rungWord_cons _ [_], wordAct_cons, wordAct_nil]
  exact e

/-- **Categorified `gl_m` keeps its relations in foams** if foams for Rouquier's 2-category that
agree with a foamation on dots, crossings, units and counits keep its relations and agree on the
left cups with `⟨h_i, λ⟩ > 0` and the left caps with `⟨h_i, λ⟩ < 0`. -/
theorem respectsRelations_of_positive
    (hd : ∀ l mu, img (Gen.dot l mu) = generatorFoam k (Gen.dot l mu))
    (hx : ∀ l l' mu, img (Gen.cross l l' mu) = generatorFoam k (Gen.cross l l' mu))
    (hu : ∀ l mu, img (Gen.unit l mu) = generatorFoam k (Gen.unit l mu))
    (hc : ∀ l mu, img (Gen.counit l mu) = generatorFoam k (Gen.counit l mu)) :
    RespectsRelations k n m := by
  refine respectsRelations_of_rouquier himg hR fun g hgd hgc => ?_
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · refine FoamEq.of_eq ?_
    simp only [imgUA, Gen.reg] at hgd hgc ⊢
    rw [genFoam_gen_dot hd, diagramFoam_gen_dot, if_pos (by simpa [Gen.dom] using hgd)]
    simp [dotLayer, Gen.dot, rungWord_nil, wordAct_nil]
  · refine FoamEq.of_eq ?_
    simp only [imgUA, Gen.reg] at hgd hgc ⊢
    rw [genFoam_gen_cross hx, diagramFoam_gen_cross,
      if_pos ⟨by simpa [Gen.dom] using hgd, by simpa [Gen.cod] using hgc⟩]
    simp [crossLayer, Gen.cross, rungWord_nil, wordAct_nil]
  · refine FoamEq.of_eq ?_
    simp only [imgUA, Gen.reg] at hgd hgc ⊢
    rw [genFoam_gen_unit hu, gen, diagramFoam_ι, if_pos ⟨by simpa [Gen.dom, Gen.unit] using hgd,
      by simpa [Gen.cod, Gen.unit] using hgc⟩]
    simp [Gen.unit, rungWord_nil, wordAct_nil]
  · refine FoamEq.of_eq ?_
    simp only [imgUA, Gen.reg] at hgd hgc ⊢
    rw [genFoam_gen_counit hc, gen, diagramFoam_ι,
      if_pos ⟨by simpa [Gen.dom, Gen.counit] using hgd, by simpa [Gen.cod, Gen.counit] using hgc⟩]
    simp [Gen.counit, rungWord_nil, wordAct_nil]
  · exact imgUA_lunit_agrees himg hR hpos hneg i lam hgc
  · exact imgUA_lcounit_agrees himg hR hpos hneg i lam hgd

end Rouquier

end FoamCat
