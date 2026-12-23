import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.PrismTetrahedron
import Canon.Lemmas.InfinityCat.SectionsPrism

/-!
# Right adjoints of restriction of coCartesian sections by Beck–Chevalley

Let `q : X ⟶ S` be a coCartesian and Cartesian fibration over a quasicategory, `M : P ⟶ S` and
`W` a homotopy from the identity of `P` to a map `w`.  Suppose the squares of `M ∘ W` over the
edges of `P` satisfy the Beck–Chevalley condition: in a square over one of them with Cartesian
components and coCartesian end, the start is coCartesian.  Then the Cartesian pullback along
`M ∘ W` of a coCartesian section over `M ∘ w` is a coCartesian section over `M`, and it is the
value of a right adjoint of restriction along `w`: the counit is the comparison of the
coCartesian homotopy `W` with the Cartesian one.  For the shift of a simplicial index and `w` the
extra coface this gives the adjoint of the projection of a totalisation to its zeroth term, with
monad a pushforward followed by a pullback, as in the proof of Theorem 4.7 of Ben-Zvi, Francis
and Nadler.

## Main results

* `InfinityCat.exists_cartesian_section`: the pullback is a coCartesian section.
* `InfinityCat.exists_arrow_coCartesianSectionsRestrict`: it is final in the homotopy category.
* `InfinityCat.exists_adjunction_coCartesianSectionsRestrict`: the right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {P X S K : SSet.{u}} {q : X ⟶ S}

/-- Degeneracies `Δ[2] ⟶ Δ[1]` and their faces. -/
theorem δ_σ_two :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ∧
    (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ ∧
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ ∧
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ ∧
    (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ ∧
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- The start of a side of a prism is a vertex of the prism. -/
theorem ι₀_whiskerLeft_δ (i : Fin 3) : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ i =
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove 0))) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext d x
  apply SSet.stdSimplex.ext
  intro l
  rfl

/-- The end of a side of a prism is a vertex of the prism. -/
theorem ι₁_whiskerLeft_δ (i : Fin 3) : (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ i =
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove 1))) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext d x
  apply SSet.stdSimplex.ext
  intro l
  rfl

/-- A constant reparametrisation of a homotopy is a constant homotopy at an end. -/
theorem whiskerLeft_const_comp (H : P ⊗ Δ[1] ⟶ S) {n : ℕ} (j : Fin 2) :
    P ◁ (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[n] : SSet.{u}) ⟶ Δ[1]) ≫ H =
      fst P Δ[n] ≫ lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H := by
  rw [← Category.assoc (fst P Δ[n])]
  refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

variable (W : P ⊗ Δ[1] ⟶ P) {w : P ⟶ P} (W₀ : ι₀ ≫ W = 𝟙 P) (W₁ : ι₁ ≫ W = w) (M : P ⟶ S)

include W₀ in
/-- The faces of the prism `(0, 0, 1)` over a homotopy. -/
theorem δ_prism_zero :
    P ◁ stdSimplex.δ 0 ≫ P ◁ stdSimplex.σ (0 : Fin 2) ≫ W ≫ M = W ≫ M ∧
    P ◁ stdSimplex.δ 1 ≫ P ◁ stdSimplex.σ (0 : Fin 2) ≫ W ≫ M = W ≫ M ∧
    P ◁ stdSimplex.δ 2 ≫ P ◁ stdSimplex.σ (0 : Fin 2) ≫ W ≫ M = fst _ _ ≫ M := by
  obtain ⟨-, -, -, h₀, h₁, h₂⟩ := δ_σ_two.{u}
  refine ⟨?_, ?_, ?_⟩ <;> rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  · rw [h₀, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [h₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [h₂, whiskerLeft_const_comp]
    exact congrArg (fst P Δ[1] ≫ ·) ((reassoc_of% W₀) M)

include W₁ in
/-- The faces of the prism `(0, 1, 1)` over a homotopy. -/
theorem δ_prism_one :
    P ◁ stdSimplex.δ 0 ≫ P ◁ stdSimplex.σ (1 : Fin 2) ≫ W ≫ M = fst _ _ ≫ w ≫ M ∧
    P ◁ stdSimplex.δ 1 ≫ P ◁ stdSimplex.σ (1 : Fin 2) ≫ W ≫ M = W ≫ M ∧
    P ◁ stdSimplex.δ 2 ≫ P ◁ stdSimplex.σ (1 : Fin 2) ≫ W ≫ M = W ≫ M := by
  obtain ⟨h₀, h₁, h₂, -, -, -⟩ := δ_σ_two.{u}
  refine ⟨?_, ?_, ?_⟩ <;> rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  · rw [h₀, whiskerLeft_const_comp]
    exact congrArg (fst P Δ[1] ≫ ·) ((reassoc_of% W₁) M)
  · rw [h₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [h₂, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The half `(0, 0), (1, 0), (1, 1)` of the square of a homotopy and a morphism. -/
noncomputable def lowerHalf (f : P ⊗ Δ[1] ⟶ X) : P ⊗ Δ[2] ⟶ X :=
  lift (P ◁ stdSimplex.σ (1 : Fin 2) ≫ W) (snd _ _ ≫ stdSimplex.σ (0 : Fin 2)) ≫ f

/-- The half `(0, 0), (0, 1), (1, 1)` of the square of a homotopy and a morphism. -/
noncomputable def upperHalf (f : P ⊗ Δ[1] ⟶ X) : P ⊗ Δ[2] ⟶ X :=
  lift (P ◁ stdSimplex.σ (0 : Fin 2) ≫ W) (snd _ _ ≫ stdSimplex.σ (1 : Fin 2)) ≫ f

/-- A face of a half of the square. -/
theorem whiskerLeft_δ_half (i : Fin 3) (a b : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (f : P ⊗ Δ[1] ⟶ X) :
    P ◁ stdSimplex.δ i ≫ lift (P ◁ a ≫ W) (snd _ _ ≫ b) ≫ f =
      lift (P ◁ (stdSimplex.δ i ≫ a) ≫ W) (snd _ _ ≫ stdSimplex.δ i ≫ b) ≫ f := by
  rw [← Category.assoc, comp_lift, whiskerLeft_snd_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

include W₀ W₁ in
/-- The sides of the two halves of the square. -/
theorem δ_halves (f : P ⊗ Δ[1] ⟶ X) :
    P ◁ stdSimplex.δ 2 ≫ lowerHalf W f = W ≫ ι₀ ≫ f ∧
    P ◁ stdSimplex.δ 0 ≫ lowerHalf W f = w ▷ Δ[1] ≫ f ∧
    P ◁ stdSimplex.δ 2 ≫ upperHalf W f = f ∧
    P ◁ stdSimplex.δ 0 ≫ upperHalf W f = W ≫ ι₁ ≫ f ∧
    P ◁ stdSimplex.δ 1 ≫ lowerHalf W f = P ◁ stdSimplex.δ 1 ≫ upperHalf W f := by
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂⟩ := δ_σ_two.{u}
  simp only [lowerHalf, upperHalf, whiskerLeft_δ_half, a₀, a₁, a₂, b₀, b₁, b₂,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · rw [← Category.assoc W]
    refine congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · refine congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    rw [whiskerLeft_const_comp, lift_fst, whiskerRight_fst]
    exact congrArg (fst P Δ[1] ≫ ·) W₁
  · refine (congrArg (· ≫ f) ?_).trans (Category.id_comp f)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    rw [whiskerLeft_const_comp, lift_fst, Category.id_comp]
    exact (congrArg (fst P Δ[1] ≫ ·) W₀).trans (Category.comp_id _)
  · rw [← Category.assoc W]
    refine congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The halves of the square over a morphism that lies over the constant homotopy. -/
theorem halves_comp {f : P ⊗ Δ[1] ⟶ X} (hf : f ≫ q = fst _ _ ≫ M) :
    lowerHalf W f ≫ q = P ◁ stdSimplex.σ (1 : Fin 2) ≫ W ≫ M ∧
    upperHalf W f ≫ q = P ◁ stdSimplex.σ (0 : Fin 2) ≫ W ≫ M := by
  simp [lowerHalf, upperHalf, hf]

/-- The faces of the degeneracies `Δ[3] ⟶ Δ[2]` used for the tetrahedra. -/
theorem δ_σ_three (j : Fin 2) :
    (stdSimplex.δ (0 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (2 : Fin 3) ≫
        stdSimplex.σ j = (if j = 0 then stdSimplex.σ 1 else
          SSet.const (stdSimplex.obj₀Equiv.symm 1)) ∧
    (stdSimplex.δ (1 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (2 : Fin 3) ≫
        stdSimplex.σ j = stdSimplex.σ 1 ∧
    (stdSimplex.δ (2 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (2 : Fin 3) ≫
        stdSimplex.σ j = stdSimplex.σ j ∧
    (stdSimplex.δ (3 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (2 : Fin 3) ≫
        stdSimplex.σ j = stdSimplex.σ j := by
  fin_cases j <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

variable [Quasicategory S]

include W₁ in
omit [Quasicategory S] in
/-- The Cartesian pullback along a homotopy of a coCartesian section is one, by Beck–Chevalley. -/
theorem exists_cartesian_section (hq' : IsCoCartesianFibration (opFunctor.map q))
    (hBC : ∀ (e : P _⦋1⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ X),
      σ ≫ q = SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ W ≫ M →
      (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ σ)))) →
      IsCoCartesianEdge q (SSet.yonedaEquiv (ι₁ ≫ σ)) →
      IsCoCartesianEdge q (SSet.yonedaEquiv (ι₀ ≫ σ)))
    (t : P ⟶ X) (ht : t ≫ q = w ≫ M) (hte : ∀ e : P _⦋1⦌, IsCoCartesianEdge q (t.app _ e)) :
    ∃ b : P ⊗ Δ[1] ⟶ X, b ≫ q = W ≫ M ∧ ι₁ ≫ b = t ∧
      (∀ k : P _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))) ∧
      ∀ e : P _⦋1⦌, IsCoCartesianEdge q ((ι₀ ≫ b).app _ e) := by
  obtain ⟨b, hbq, hb₁, hbe⟩ := exists_cartesian_transport hq' t (W ≫ M)
    (by rw [ht, ← Category.assoc, W₁])
  refine ⟨b, hbq, hb₁, hbe, fun e => ?_⟩
  have key := hBC e (SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ b) (by rw [Category.assoc, hbq])
    (fun k => by
      refine cast (congrArg (fun z => IsCoCartesianEdge _ (opObjEquiv.symm z)) ?_)
        (hbe ((SSet.yonedaEquiv.symm e).app _ k))
      refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc]
      refine congrArg (· ≫ b) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
      rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, const_comp])
    (by
      rw [ι₁_comp_assoc, hb₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hte e)
  rwa [ι₀_comp_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at key

variable {g : P ⊗ Δ[0] ⟶ S}

include W₀ W₁ in
/-- Every section over `M ∘ w` receives an arrow from the restriction of its Cartesian pullback
through which all others factor, with no endomorphisms over it other than invertible ones. -/
theorem exists_arrow_coCartesianSectionsRestrict (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) (hg : g = fst _ _ ≫ M)
    (hBC : ∀ (e : P _⦋1⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ X),
      σ ≫ q = SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ W ≫ M →
      (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ σ)))) →
      IsCoCartesianEdge q (SSet.yonedaEquiv (ι₁ ≫ σ)) →
      IsCoCartesianEdge q (SSet.yonedaEquiv (ι₀ ≫ σ)))
    (d : (coCartesianSections q (w ▷ Δ[0] ≫ g) : SSet.{u}) _⦋0⦌) :
    ∃ (a : (coCartesianSections q g : SSet.{u}) _⦋0⦌)
      (ε : Edge ((coCartesianSectionsRestrict q g w).app _ a) d),
      (∃ b : P ⊗ Δ[1] ⟶ X, b ≫ q = W ≫ M ∧ ι₀ ≫ b = sectionMap a ∧ ι₁ ≫ b = sectionMap d ∧
        ∀ k : P _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
          (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))) ∧
      (∀ x (δ : Edge ((coCartesianSectionsRestrict q g w).app _ x) d), ∃ f : Edge x a,
        Nonempty (Edge.CompStruct (f.map (coCartesianSectionsRestrict q g w)) ε δ)) ∧
      ∀ f : Edge a a,
        Nonempty (Edge.CompStruct (f.map (coCartesianSectionsRestrict q g w)) ε ε) →
          (coCartesianSections q g : SSet.{u}).IsInvertibleEdge f.edge := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hg' : w ▷ Δ[0] ≫ g = fst _ _ ≫ w ≫ M := by rw [hg, whiskerRight_fst_assoc]
  obtain ⟨π₀₀, π₀₁, π₀₂⟩ := δ_prism_zero W W₀ M
  obtain ⟨π₁₀, π₁₁, π₁₂⟩ := δ_prism_one W W₁ M
  let τ (j : Fin 2) : P ⊗ Δ[3] ⟶ S :=
    P ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ j) ≫ W ≫ M
  obtain ⟨τ₁₀, τ₁₁, τ₁₂, τ₁₃⟩ := δ_σ_three.{u} 0
  obtain ⟨τ₂₀, τ₂₁, τ₂₂, τ₂₃⟩ := δ_σ_three.{u} 1
  have hτ : ∀ (i : Fin 4) (j : Fin 2) (r : (Δ[2] : SSet.{u}) ⟶ Δ[1]),
      stdSimplex.δ i ≫ stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ j = r →
      P ◁ stdSimplex.δ i ≫ τ j = P ◁ r ≫ W ≫ M := fun i j r h => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h]
  have hτ₂₀ : P ◁ stdSimplex.δ 0 ≫ τ 1 = fst _ _ ≫ w ≫ M := by
    rw [hτ 0 1 _ τ₂₀, if_neg (by decide), whiskerLeft_const_comp]
    exact congrArg (fst P Δ[2] ≫ ·) ((reassoc_of% W₁) M)
  -- the pullback and the counit
  obtain ⟨b, hbq, hb₁, hbe, hbR⟩ := exists_cartesian_section W W₁ M hq' hBC (sectionMap d)
    (sectionMap_comp hg' d) (isCoCartesianEdge_sectionMap d)
  obtain ⟨a, ha⟩ := exists_sectionMap hg (ι₀ ≫ b) (by
    rw [Category.assoc, hbq]
    exact ((reassoc_of% W₀) M)) hbR
  have hcomp : ∀ (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (k : P _⦋0⦌),
      IsCoCartesianEdge q
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ W ≫ sectionMap x)) := fun x k => by
    rw [component_comp]
    exact isCoCartesianEdge_sectionMap x _
  obtain ⟨σε, hσε₂, hσε₁, hσεq⟩ := exists_prism_of_coCartesian hq.1 (W ≫ sectionMap a) b
    (by rw [reassoc_of% W₀, ha]) (hcomp a) (P ◁ stdSimplex.σ (1 : Fin 2) ≫ W ≫ M)
    (by rw [π₁₂, Category.assoc, sectionMap_comp hg]) (by rw [π₁₁, hbq])
  obtain ⟨ε, hε⟩ := exists_sectionEdge_prism hg' ((coCartesianSectionsRestrict q g w).app _ a) d
    (P ◁ stdSimplex.δ 0 ≫ σε)
    (by
      rw [sectionMap_restrict, ← W₁, Category.assoc, ← hσε₂, ← Category.assoc, ι₀_whiskerLeft_δ,
        ← Category.assoc ι₁, ι₁_whiskerLeft_δ]
      rfl)
    (by
      rw [← hb₁, ← hσε₁, ← Category.assoc, ι₁_whiskerLeft_δ, ← Category.assoc ι₁,
        ι₁_whiskerLeft_δ]
      rfl)
    (by rw [Category.assoc, hσεq, π₁₀])
  refine ⟨a, ε, ⟨b, hbq, ha.symm, hb₁, hbe⟩, fun x δ => ?_, fun f hf => ?_⟩
  -- every arrow factors through the counit
  · obtain ⟨σd, hσd₂, hσd₀, hσdq⟩ := exists_prism_over (q := q) (W ≫ sectionMap x)
      (sectionPrism δ.edge) (by rw [reassoc_of% W₁, ι₀_sectionPrism, sectionMap_restrict])
      (P ◁ stdSimplex.σ (1 : Fin 2) ≫ W ≫ M)
      (by rw [π₁₂, Category.assoc, sectionMap_comp hg]) (by rw [π₁₀, sectionPrism_comp hg'])
    obtain ⟨σf, hσf₀, hσf₁, hσfq⟩ := exists_prism_of_cartesian hq'.1 b (P ◁ stdSimplex.δ 1 ≫ σd)
      (by
        rw [hb₁, ← ι₁_sectionPrism δ, ← hσd₀, ← Category.assoc, ι₁_whiskerLeft_δ,
          ← Category.assoc ι₁, ι₁_whiskerLeft_δ]
        rfl) hbe
      (P ◁ stdSimplex.σ (0 : Fin 2) ≫ W ≫ M) (by rw [π₀₀, hbq])
      (by rw [π₀₁, Category.assoc, hσdq, π₁₁])
    obtain ⟨f, hf⟩ := exists_sectionEdge_prism hg x a (P ◁ stdSimplex.δ 2 ≫ σf)
      (by
        have hx : sectionMap x = ι₀ ≫ W ≫ sectionMap x := (reassoc_of% W₀) _ |>.symm
        rw [hx, ← hσd₂, ← Category.assoc, ι₀_whiskerLeft_δ]
        refine Eq.trans ?_ ((congrArg (ι₀ ≫ ·) hσf₁).trans ?_)
        · rw [← Category.assoc ι₀, ι₀_whiskerLeft_δ]
          rfl
        · rw [← Category.assoc, ι₀_whiskerLeft_δ, ← Category.assoc ι₀, ι₀_whiskerLeft_δ]
          rfl)
      (by
        rw [ha, ← hσf₀, ← Category.assoc, ι₁_whiskerLeft_δ, ← Category.assoc ι₀,
          ι₀_whiskerLeft_δ]
        rfl)
      (by rw [Category.assoc, hσfq, π₀₂])
    refine ⟨f, ?_⟩
    let φ := sectionPrism f.edge
    have hφ : φ ≫ q = fst _ _ ≫ M := sectionPrism_comp hg _
    have hφ₀ : ι₀ ≫ φ = sectionMap x := ι₀_sectionPrism f
    have hφ₁ : ι₁ ≫ φ = sectionMap a := ι₁_sectionPrism f
    obtain ⟨l₂, l₀, u₂, u₀, lu⟩ := δ_halves W W₀ W₁ φ
    obtain ⟨lq, uq⟩ := halves_comp W M hφ
    obtain ⟨t, t₀, t₁, t₂, tq⟩ := exists_face_one_over (q := q) σε σf (upperHalf W φ) (τ 0)
      (by rw [hσε₂, u₀, hφ₁]) (by rw [hσε₁, hσf₀]) (by rw [u₂]; exact hf.symm)
      (by rw [hτ 0 0 _ τ₁₀, if_pos rfl, hσεq]) (by rw [hτ 2 0 _ τ₁₂, hσfq])
      (by rw [hτ 3 0 _ τ₁₃, uq])
    obtain ⟨r, r₀, r₁, r₂, rq⟩ := exists_face_zero_over (q := q) t σd (lowerHalf W φ) (τ 1) hq.1
      (by intro k; rw [l₂, hφ₀]; exact hcomp x k)
      (by rw [hσd₂, l₂, hφ₀]) (by rw [t₂, lu]) (by rw [t₁, hσf₁])
      (by rw [hτ 1 1 _ τ₂₁, tq, hτ 1 0 _ τ₁₁]) (by rw [hτ 2 1 _ τ₂₂, hσdq])
      (by rw [hτ 3 1 _ τ₂₃, lq])
    refine nonempty_compStruct_of_prism hg' _ _ _ r (by rw [rq, hτ₂₀]) ?_ ?_ ?_
    · rw [r₂, l₀, Edge.map_edge, sectionPrism_restrict]
    · rw [r₀, t₀, hε]
    · rw [r₁, hσd₀]
  -- the endomorphisms over the counit are invertible
  · obtain ⟨s⟩ := hf
    let φ := sectionPrism f.edge
    have hφ : φ ≫ q = fst _ _ ≫ M := sectionPrism_comp hg _
    have hφ₀ : ι₀ ≫ φ = sectionMap a := ι₀_sectionPrism f
    have hφ₁ : ι₁ ≫ φ = sectionMap a := ι₁_sectionPrism f
    obtain ⟨l₂, l₀, u₂, u₀, lu⟩ := δ_halves W W₀ W₁ φ
    obtain ⟨lq, uq⟩ := halves_comp W M hφ
    have s₂ : P ◁ stdSimplex.δ 2 ≫ sectionPrism s.simplex = w ▷ Δ[1] ≫ φ := by
      rw [← sectionPrism_δ, s.d₂, Edge.map_edge, sectionPrism_restrict]
    have s₀ : P ◁ stdSimplex.δ 0 ≫ sectionPrism s.simplex = P ◁ stdSimplex.δ 0 ≫ σε := by
      rw [← sectionPrism_δ, s.d₀, hε]
    have s₁ : P ◁ stdSimplex.δ 1 ≫ sectionPrism s.simplex = P ◁ stdSimplex.δ 0 ≫ σε := by
      rw [← sectionPrism_δ, s.d₁, hε]
    obtain ⟨t, t₀, t₁, t₂, tq⟩ := exists_face_one_over (q := q) (sectionPrism s.simplex) σε
      (lowerHalf W φ) (τ 1) (by rw [s₂, l₀]) s₁ (by rw [hσε₂, l₂, hφ₀])
      (by rw [hτ₂₀, sectionPrism_comp hg']) (by rw [hτ 2 1 _ τ₂₂, hσεq])
      (by rw [hτ 3 1 _ τ₂₃, lq])
    obtain ⟨r, r₀, r₁, r₂, rq⟩ := exists_face_two_over (q := q) σε t (upperHalf W φ) (τ 0)
      (by rw [t₂, lu]) (by rw [hσε₂, u₀, hφ₁]) (by rw [t₀, s₀])
      (by rw [hτ 0 0 _ τ₁₀, if_pos rfl, hσεq])
      (by rw [hτ 1 0 _ τ₁₁, tq, hτ 1 1 _ τ₂₁]) (by rw [hτ 3 0 _ τ₁₃, uq])
    have hinv : IsInvertibleTransformation φ :=
      isInvertibleTransformation_of_cartesian_prism hq'.1 r φ b (by rw [r₂, u₂])
        (by rw [r₀, hσε₁]) (by rw [r₁, t₁, hσε₁]) hbe hφ
    have : Quasicategory (Δ[0] : SSet.{u}) :=
      ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    refine isInvertibleEdge_coCartesianFamilies_of_forall f
      (z := stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _) fun k => ?_
    obtain ⟨I⟩ := (hinv k).nonempty_invStruct
    refine cast (congrArg X.IsInvertibleEdge ?_) (⟨I.ofEq rfl⟩ : X.IsInvertibleEdge _)
    rw [show φ = P ◁ SSet.yonedaEquiv.symm f.edge ≫
        MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) from
        MonoidalClosed.uncurry_natural_left _ _, ← comp_lift_const_assoc, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]

include W₀ W₁ in
/-- **The right adjoint of restriction of coCartesian sections**, if the sections have and
restriction preserves colimits of boundaries: by Beck–Chevalley it is Cartesian pullback. -/
theorem exists_adjunction_coCartesianSectionsRestrict (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) (hg : g = fst _ _ ≫ M)
    (hBC : ∀ (e : P _⦋1⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ X),
      σ ≫ q = SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ W ≫ M →
      (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ σ)))) →
      IsCoCartesianEdge q (SSet.yonedaEquiv (ι₁ ≫ σ)) →
      IsCoCartesianEdge q (SSet.yonedaEquiv (ι₀ ≫ σ)))
    [hE : Quasicategory (coCartesianSections q g : SSet.{u})]
    [hE' : Quasicategory (coCartesianSections q (w ▷ Δ[0] ≫ g) : SSet.{u})]
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u})
      (coCartesianSections q g : SSet.{u}))
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u})
      (coCartesianSectionsRestrict q g w)) :
    ∃ R : (⟨_, hE'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hE⟩, Nonempty (Adjunction
      (C := ⟨_, hE⟩) (D := ⟨_, hE'⟩) (ObjectProperty.homMk (coCartesianSectionsRestrict q g w))
      R) := by
  refine exists_adjunction_of_homMk (C := ⟨_, hE⟩) (D := ⟨_, hE'⟩)
    (ObjectProperty.homMk (coCartesianSectionsRestrict q g w)) hC hF fun d => ?_
  obtain ⟨a, ε, -, hsurj, hend⟩ :=
    exists_arrow_coCartesianSectionsRestrict W W₀ W₁ M hq hq' hg hBC d
  refine ⟨a, ε, fun x δ => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf⟩ := hsurj x δ
    exact ⟨f, (TwoCells.nonempty_compStruct_iff _ _ _).1 hf⟩
  · exact (isInvertibleEdge_iff_isIso_homMk f).1
      (hend f ((TwoCells.nonempty_compStruct_iff _ _ _).2 hf))

end InfinityCat
