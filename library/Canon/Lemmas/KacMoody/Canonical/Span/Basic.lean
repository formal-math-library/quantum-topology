/-
The 2-morphisms of `U` between words of letters `F`: dots, crossings and bubbles on the right.
-/
import Canon.Lemmas.Bicategory.GradedIdEndAction
import Canon.Lemmas.KacMoody.Canonical.Span.Spanning
import Canon.Lemmas.KacMoody.Gamma.Finiteness

/-!
# The 2-morphisms of `U` between words of letters `F`

* `KacMoody.U.downLift`: the arrows of Rouquier's category `B` from `v.reverse` to `u.reverse` as
  2-morphisms of `U` from `F_u` to `F_v`, with `KacMoody.U.downLift_mem_deg`; on dots and
  crossings they are given by `KacMoody.Spanning.actsOn_ZdotF` and
  `KacMoody.Spanning.actsOn_ZcrossF`.
* `KacMoody.U.exists_sub_downLift_mem_divisible`: up to the bubbles of positive degree in the
  rightmost region these are all 2-morphisms from `F_u` to `F_v`.
-/

universe u v w u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a b : PresentedBicategory k act reg dom cod R}

/-- The action of an endomorphism of the identity of the source writes it to the right of the
word and composes. -/
theorem idEndAct_eq_whisker {f g : a ⟶ b} (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g) {x : List L}
    (hx : x = f.1) :
    idEndAct π η = Hom₂.comp
      (Hom₂.whisker x [] (wordAct_nil a.as) (x' := f.1) (y' := f.1) (by simp [hx]) (by simp [hx]) π)
      η := by
  subst hx
  obtain ⟨p, hp, rfl⟩ := exists_cell π
  obtain ⟨e, he, rfl⟩ := exists_cell η
  rw [idEndAct, leftUnitor_inv_eq_cell, leftUnitor_hom_eq_cell, cell_whiskerRight,
    cell_comp_cell, cell_comp_cell, cell_comp_cell]
  exact Hom₂.mk_congr (by simp)

end PresentedBicategory

namespace KacMoody

namespace U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

section Lift

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  {a b : U k α h Q c}

/-- The word `F_(u.reverse.reverse)` written between empty words is `F_u`. -/
theorem downLift_word {f : a ⟶ b} {u : List I} (hf : f.1 = Spanning.Fword u) :
    [] ++ (Spanning.Fword u.reverse).reverse ++ [] = f.1 := by
  simp [hf, Spanning.Fword_reverse]

/-- The arrows of `B` from `v.reverse` to `u.reverse`, bent to 2-morphisms of `U` from `F_u` to
`F_v`. -/
noncomputable def downLift (f g : a ⟶ b) {u v : List I} (hf : f.1 = Spanning.Fword u)
    (hg : g.1 = Spanning.Fword v) : HalfHom Q v.reverse u.reverse →ₗ[k] (f ⟶ g) where
  toFun t := Hom₂.whisker [] [] (wordAct_nil a.as) (downLift_word hf) (downLift_word hg)
    (Spanning.downHom (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      hQ0 hQs a.as v.reverse u.reverse t)
  map_add' t t' := by
    rw [map_add]
    exact Hom₂.whisker_add _ _ _ _ _ _ _
  map_smul' r t := by
    rw [map_smul]
    exact Hom₂.whisker_smul _ _ _ _ _ r _

end Lift

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- The bent arrows have the degrees of the arrows. -/
theorem downLift_mem_deg {a b : U k α h Q c} (f g : a ⟶ b) {u v : List I}
    (hf : f.1 = Spanning.Fword u) (hg : g.1 = Spanning.Fword v) {n : ℤ}
    {t : HalfHom Q v.reverse u.reverse}
    (ht : t ∈ halfDegree Q C.pairing v.reverse u.reverse n) :
    downLift hQ0 hQs f g hf hg t ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n :=
  Hom₂.whisker_mem_degree [] [] (wordAct_nil a.as) (downLift_word hf) (downLift_word hg)
    (Spanning.downHom_mem_degree hQ0 hQs C hα a.as ht)

/-- **The 2-morphisms between two words of letters `F`.** A homogeneous 2-morphism from `F_u` to
`F_v` is a bent arrow of `B` of the same degree up to sums of composites with an endomorphism of
positive degree of the identity of the rightmost region, that is of the source. -/
theorem exists_sub_downLift_mem_divisible
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    {a b : U k α h Q c} (f g : a ⟶ b) {u v : List I} (hf : f.1 = Spanning.Fword u)
    (hg : g.1 = Spanning.Fword v) (n : ℤ) (x : f ⟶ g)
    (hx : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ t ∈ halfDegree Q C.pairing v.reverse u.reverse n,
      x - downLift hQ0 hQs f g hf hg t ∈ Grading.divisible f g 1 n := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i) :=
    fun i j => hQs j i
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  have hu : (Spanning.Fword u.reverse).reverse = f.1 := by
    simp [hf, Spanning.Fword_reverse]
  have hv : (Spanning.Fword v.reverse).reverse = g.1 := by
    simp [hg, Spanning.Fword_reverse]
  have hR : ∀ lam x y ρ, ρ ∈ (coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n :=
    fun lam x y _ hρ _ => hρ.elim
      (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0
        lam x y) (extendedRel_homogeneous hα c lam x y)
  obtain ⟨t, htI⟩ := Spanning.exists_sub_downHom_mem_rightIdeal (α := α)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (h := h) (c := c) C
    hQ0 hQs hα (a := a.as) (b := b.as) v.reverse u.reverse (by rw [hv]; exact g.2)
    (U.star c C hα hQ0 hQ hQsymm ht b.as) (Spanning.bubbleSlide C hα hQ0 hQsymm hQ ht a.as)
    (Hom₂.whisker [] [] (wordAct_nil a.as) (by simp [hu]) (by simp [hv]) x)
  -- the homogeneous component of degree `n`
  obtain ⟨t₀, ht₀, ht₀'⟩ : Hom₂.proj (Gen.deg C h (leftDeg C h)) hR a.as _ _ n
      (Spanning.downHom (α := α)
        (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
        hQ0 hQs a.as v.reverse u.reverse t) ∈
      (halfDegree Q C.pairing v.reverse u.reverse n).map (Spanning.downHom (α := α)
        (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
        hQ0 hQs a.as v.reverse u.reverse) := by
    have ht' : t ∈ ⨆ n, halfDegree Q C.pairing v.reverse u.reverse n := by
      rw [Hom₂.iSup_degree]
      exact Submodule.mem_top
    clear htI
    induction ht' using Submodule.iSup_induction' with
    | mem m t htm =>
      rw [Hom₂.proj_of_mem_degree hR (Spanning.downHom_mem_degree hQ0 hQs C hα a.as htm)]
      split_ifs with hnm
      · subst hnm
        exact Submodule.mem_map_of_mem htm
      · exact zero_mem _
    | zero =>
      rw [map_zero, map_zero]
      exact zero_mem _
    | add t t' _ _ ih ih' =>
      rw [map_add, map_add]
      exact add_mem ih ih'
  refine ⟨t₀, ht₀, ?_⟩
  have h1 := Hom₂.proj_mem_closure_of_mem_rightIdeal hR htI n
  rw [map_sub, Hom₂.proj_of_mem_degree hR
    (Hom₂.whisker_mem_degree [] [] (wordAct_nil a.as) _ _ hx), if_pos rfl, ← ht₀'] at h1
  -- back at the words `F_u` and `F_v`
  let W : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a.as
      (Spanning.Fword u.reverse).reverse (Spanning.Fword v.reverse).reverse →+
      (f ⟶ g) :=
    AddMonoidHom.mk' (fun z => Hom₂.whisker [] [] (wordAct_nil a.as) (downLift_word hf)
      (downLift_word hg) z) fun z z' => Hom₂.whisker_add _ _ _ _ _ z z'
  have h2 := AddSubgroup.mem_map_of_mem W h1
  rw [AddMonoidHom.map_closure] at h2
  rw [map_sub, show W (Hom₂.whisker [] [] (wordAct_nil a.as) (by simp [hu]) (by simp [hv]) x) = x
    from by
      obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk x
      exact Hom₂.mk_congr
        (show whisk k [] [] (whisk k [] [] m) = m by rw [whisk_nil, whisk_nil])] at h2
  refine (AddSubgroup.closure_le _).2 ?_ h2
  rintro _ ⟨_, ⟨m, π, η, hm, hπ, hη, rfl⟩, rfl⟩
  have e : W (Hom₂.comp (Hom₂.rightAct (Spanning.Fword u.reverse).reverse π) η) =
      idEndAct π (W η) := by
    refine Eq.trans ?_ (idEndAct_eq_whisker π (W η) hu).symm
    exact Hom₂.whisker_comp [] [] (wordAct_nil a.as) (downLift_word hf) (downLift_word hf)
      (downLift_word hg) _ η |>.trans (congrArg (fun z => Hom₂.comp z (W η)) (by
        obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk π
        exact Hom₂.mk_congr (by simp [whisk_nil])))
  rw [e]
  exact Grading.idEndAct_mem_divisible (by omega) hπ
    (Hom₂.whisker_mem_degree [] [] (wordAct_nil a.as) (downLift_word hf) (downLift_word hg) hη)

end U

end KacMoody
