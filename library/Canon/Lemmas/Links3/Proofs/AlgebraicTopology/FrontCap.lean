import Canon.AlgebraicTopology.SingularHomology.Cochain
import Canon.Lemmas.AlgebraicTopology.CapReversal

/-!
# The two cap products by front faces

`AlgebraicTopology.frontCapChain` caps the chains on all singular simplices,
`TopCat.singularCapProduct` the normalized chains, in which the degenerate simplices are zero.
Passing from the first chains to the second takes the one product to the other.

## Main results

* `existsUnique_cochain`: the normalized cochains are the cochains that vanish on the degenerate
  simplices.
* `singularCapProduct_normalize`: the two cap products agree.
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
open scoped TensorProduct

universe u

namespace Published3.Links.FrontCap

section Faces

variable {S : SSet.{u}}

/-- A simplex is degenerate if it comes along a map that takes two vertices to one. -/
theorem map_mem_degenerate {p m : ℕ} (g : ⦋p⦌ ⟶ ⦋m⦌) (hg : ¬ Function.Injective g.toOrderHom)
    (y : S _⦋m⦌) : S.map g.op y ∈ S.degenerate p := by
  cases p with
  | zero => exact absurd (Function.injective_of_subsingleton (α := Fin 1) _) hg
  | succ k =>
    obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective g hg
    rw [op_comp, Functor.map_comp_apply]
    exact SSet.σ_mem_degenerate S i _

/-- If a simplex is degenerate, so is its front face or its back face. -/
theorem degenerate_front_or_back {p q : ℕ} {x : S _⦋p + q⦌} (hx : x ∈ S.degenerate (p + q)) :
    S.map (frontFace p (p + q)).op x ∈ S.degenerate p ∨
      S.map (backFace q (p + q)).op x ∈ S.degenerate q := by
  obtain ⟨m, hm, f, y, rfl⟩ := hx
  by_contra h
  rw [not_or, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h
  have h1 : Function.Injective (frontFace p (p + q) ≫ f).toOrderHom :=
    not_not.1 fun h' => h.1 (map_mem_degenerate _ h' y)
  have h2 : Function.Injective (backFace q (p + q) ≫ f).toOrderHom :=
    not_not.1 fun h' => h.2 (map_mem_degenerate _ h' y)
  have front : ∀ i j : Fin (p + q + 1), i.val ≤ p → j.val ≤ p →
      f.toOrderHom i = f.toOrderHom j → i = j := fun i j hi hj e => by
    have hf : ∀ k : Fin (p + q + 1), ∀ hk : k.val ≤ p,
        (frontFace p (p + q)).toOrderHom (⟨k, by omega⟩ : Fin (p + 1)) = k := fun k hk =>
      Fin.ext (min_eq_left (by omega))
    have := @h1 (⟨i, by omega⟩ : Fin (p + 1)) (⟨j, by omega⟩ : Fin (p + 1))
      ((congrArg f.toOrderHom (hf i hi)).trans (e.trans (congrArg f.toOrderHom (hf j hj)).symm))
    exact Fin.ext (Fin.mk.inj_iff.1 this)
  have back : ∀ i j : Fin (p + q + 1), p ≤ i.val → p ≤ j.val →
      f.toOrderHom i = f.toOrderHom j → i = j := fun i j hi hj e => by
    have hf : ∀ k : Fin (p + q + 1), ∀ hk : p ≤ k.val,
        (backFace q (p + q)).toOrderHom (⟨k - p, by omega⟩ : Fin (q + 1)) = k := fun k hk =>
      Fin.ext (show p + q - (q - (k.val - p)) = k by omega)
    have := @h2 (⟨i - p, by omega⟩ : Fin (q + 1)) (⟨j - p, by omega⟩ : Fin (q + 1))
      ((congrArg f.toOrderHom (hf i hi)).trans (e.trans (congrArg f.toOrderHom (hf j hj)).symm))
    have := Fin.mk.inj_iff.1 this
    exact Fin.ext (by omega)
  have inj : ∀ i j : Fin (p + q + 1), i ≤ j → f.toOrderHom i = f.toOrderHom j → i = j := by
    intro i j hij e
    by_cases hj : j.val ≤ p
    · exact front i j (le_trans hij hj) hj e
    by_cases hi : p ≤ i.val
    · exact back i j hi (by omega) e
    refine absurd (front i ⟨p, by omega⟩ (by omega) le_rfl (le_antisymm ?_ ?_)) ?_
    · exact f.toOrderHom.monotone (Fin.le_def.2 (by simp only []; omega))
    · exact e ▸ f.toOrderHom.monotone (Fin.le_def.2 (by simp only []; omega))
    · exact fun h => hi (congrArg Fin.val h).ge
  have := Fintype.card_le_of_injective f.toOrderHom fun i j e =>
    (le_total i j).elim (fun h => inj i j h e) fun h => (inj j i h e.symm).symm
  simp only [SimplexCategory.len_mk, Fintype.card_fin] at this
  omega

end Faces

variable (R : Type u) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The normalized chain of a degenerate simplex is zero. -/
theorem normalizedSimplexChain_eq_zero {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : σ ∈ (TopCat.toSSet.obj (TopCat.of X)).degenerate n) :
    TopCat.normalizedSimplexChain R (TopCat.of X) σ = 0 := by
  rw [TopCat.normalizedSimplexChain, SSet.ιNormalizedChainComplex_eq_zero _ σ hσ,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  exact map_zero _

/-- A map out of the normalized chains given on the nondegenerate simplices has the given value at
the chain of such a simplex. -/
theorem desc_apply {n : ℕ} {M : ModuleCat.{u} R}
    (F : (TopCat.toSSet.obj (TopCat.of X)).nonDegenerate n → (ModuleCat.of R R ⟶ M))
    (σ : (TopCat.toSSet.obj (TopCat.of X)).nonDegenerate n) :
    (Cofan.IsColimit.desc ((TopCat.toSSet.obj (TopCat.of X)).isColimitCofanNormalizedChainComplex
        (ModuleCat.of R R) n) F).hom
      ((((TopCat.toSSet.obj (TopCat.of X)).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl).hom.hom
        (TopCat.normalizedSimplexChain R (TopCat.of X) σ.1)) = (F σ).hom 1 := by
  have key : (TopCat.toSSet.obj (TopCat.of X)).ιNormalizedChainComplex σ.1 ≫
      (((TopCat.toSSet.obj (TopCat.of X)).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl).inv ≫
      (((TopCat.toSSet.obj (TopCat.of X)).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl).hom ≫
      Cofan.IsColimit.desc ((TopCat.toSSet.obj (TopCat.of X)).isColimitCofanNormalizedChainComplex
        (ModuleCat.of R R) n) F = F σ := by
    rw [Iso.inv_hom_id_assoc]
    exact Cofan.IsColimit.fac _ F σ
  exact congrArg (fun g => g.hom (1 : R)) key

/-- A normalized cochain is determined by its values on the simplices. -/
theorem cochain_ext {M : ModuleCat.{u} R} {n : ℕ}
    {f g : (TopCat.normalizedSingularChains R (TopCat.of X)).X n →ₗ[R] M}
    (h : ∀ σ, f (TopCat.normalizedSimplexChain R (TopCat.of X) σ) =
      g (TopCat.normalizedSimplexChain R (TopCat.of X) σ)) : f = g := by
  let e := ((TopCat.toSSet.obj (TopCat.of X)).normalizedChainComplex (ModuleCat.of R R)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := n) rfl
  have key : e.inv ≫ ModuleCat.ofHom f = e.inv ≫ ModuleCat.ofHom g :=
    SSet.normalizedChainComplex_hom_ext _ fun σ _ => ModuleCat.hom_ext (LinearMap.ext_ring (h σ))
  exact congrArg ModuleCat.Hom.hom ((cancel_epi e.inv).1 key)

/-- The normalized cochains with values in a module are the functions on the singular simplices
that vanish on the degenerate ones. -/
theorem existsUnique_cochain (M : ModuleCat.{u} R) (n : ℕ)
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → M)
    (hφ : ∀ σ ∈ (TopCat.toSSet.obj (TopCat.of X)).degenerate n, φ σ = 0) :
    ∃! f : (TopCat.normalizedSingularChains R (TopCat.of X)).X n →ₗ[R] M,
      ∀ σ, f (TopCat.normalizedSimplexChain R (TopCat.of X) σ) = φ σ := by
  obtain ⟨f, hf⟩ : ∃ f : (TopCat.normalizedSingularChains R (TopCat.of X)).X n →ₗ[R] M,
      ∀ σ, f (TopCat.normalizedSimplexChain R (TopCat.of X) σ) = φ σ := by
    refine ⟨(Cofan.IsColimit.desc
        ((TopCat.toSSet.obj (TopCat.of X)).isColimitCofanNormalizedChainComplex
          (ModuleCat.of R R) n)
        fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R M (φ σ.1))).hom ∘ₗ
      (((TopCat.toSSet.obj (TopCat.of X)).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl).hom.hom, fun σ => ?_⟩
    by_cases hσ : σ ∈ (TopCat.toSSet.obj (TopCat.of X)).degenerate n
    · rw [normalizedSimplexChain_eq_zero R X hσ, map_zero, hφ σ hσ]
    · exact (desc_apply R X _ ⟨σ, hσ⟩).trans (one_smul R _)
  exact ⟨f, hf, fun g hg => cochain_ext R X fun σ => (hg σ).trans (hf σ).symm⟩

/-- The normalized chain of a singular chain: the degenerate simplices are dropped. -/
noncomputable def normalize (n : ℕ) :
    singularChain X n →ₗ[ℤ] (TopCat.normalizedSingularChains R (TopCat.of X)).X n :=
  Finsupp.linearCombination ℤ (TopCat.normalizedSimplexChain R (TopCat.of X))

/-- **The two cap products agree**: for a normalized cochain `f` with integer values `α`, capping
the normalized chain of `c` with `f` gives the normalized chain of the cap product of `c` with `α`
by front faces. -/
theorem singularCapProduct_normalize (p q : ℕ)
    (f : (TopCat.normalizedSingularChains R (TopCat.of X)).X p →ₗ[R] ModuleCat.of R R)
    (α : singularCochain X ℤ p)
    (h : ∀ σ, f (TopCat.normalizedSimplexChain R (TopCat.of X) σ) = (α σ : R))
    (c : singularChain X (p + q)) :
    TopCat.singularCapProduct R (TopCat.of X) (ModuleCat.of R R) p q f (normalize R X (p + q) c) =
      normalize R X q (frontCapChain p q (p + q) α c) ⊗ₜ[R] (1 : R) := by
  have front : SimplexCategory.subinterval (n := p + q) 0 p (by omega) = frontFace p (p + q) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    change i.val + 0 = min i.val (p + q)
    have := i.isLt
    simp only [SimplexCategory.len_mk] at this
    omega
  have back : SimplexCategory.subinterval (n := p + q) p q le_rfl = backFace q (p + q) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    change i.val + p = p + q - (q - i.val)
    have := i.isLt
    simp only [SimplexCategory.len_mk] at this
    omega
  have hs : ∀ (x : (TopCat.normalizedSingularChains R (TopCat.of X)).X q) (k : ℤ),
      (k • x) ⊗ₜ[R] (1 : R) = x ⊗ₜ[R] (k : R) := fun x k => by
    rw [TensorProduct.smul_tmul, zsmul_one]
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | single σ k =>
    simp only [normalize, frontCapChain, Finsupp.linearCombination_single, map_zsmul]
    rw [← TensorProduct.smul_tmul', hs, ← h]
    congr 1
    by_cases hσ : σ ∈ (TopCat.toSSet.obj (TopCat.of X)).degenerate (p + q)
    · rw [normalizedSimplexChain_eq_zero R X hσ, map_zero]
      rcases degenerate_front_or_back hσ with hσ | hσ
      · rw [normalizedSimplexChain_eq_zero R X hσ, map_zero, TensorProduct.tmul_zero]
      · rw [normalizedSimplexChain_eq_zero R X hσ, TensorProduct.zero_tmul]
    · rw [← front, ← back]
      refine (congrArg (fun φ : ((TopCat.normalizedSingularChains R (TopCat.of X)).X p →ₗ[R]
        ModuleCat.of R R) →ₗ[R] _ => φ f) (desc_apply R X (M := ModuleCat.of R (_ →ₗ[R] _)) _
          ⟨σ, hσ⟩)).trans ?_
      rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
      rfl

end Published3.Links.FrontCap
