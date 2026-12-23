import Canon.Lemmas.Links2.RelativeMayerVietoris
import Canon.Lemmas.SingularHomology.RelativeUniv
import Mathlib.Algebra.Exact.Basic

/-!
# The relative Mayer–Vietoris sequence of local homology

For closed subsets `K₁` and `K₂` of a space `M` the maps `a ↦ (a, a)` and `(a, b) ↦ a - b` between
the local homology modules along `K₁ ∪ K₂`, `K₁`, `K₂` and `K₁ ∩ K₂`, with the connecting
homomorphism of the short exact sequence of relative chains, form an exact sequence. The connecting
homomorphism is computed on chains.
-/

universe u

open CategoryTheory Limits TopCat

namespace Published2.RelativeMayerVietoris

section Biprod

open HomologicalComplex

variable {R : Type u} [CommRing R] (A B : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)

/-- The maps induced on homology by composable maps of complexes, on elements. -/
theorem homologyMap_homologyMap {X Y Z : ChainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.homology n) :
    (homologyMap g n).hom ((homologyMap f n).hom x) = (homologyMap (f ≫ g) n).hom x :=
  congrArg (fun φ => φ.hom x) (homologyMap_comp f g n).symm

/-- Equal maps of complexes induce equal maps on homology, on elements. -/
theorem homologyMap_congr {X Y : ChainComplex (ModuleCat.{u} R) ℤ} {f g : X ⟶ Y} (h : f = g)
    (x : X.homology n) : (homologyMap f n).hom x = (homologyMap g n).hom x := by
  rw [h]

/-- The map induced on homology by the opposite of a map of complexes, on elements. -/
theorem homologyMap_neg_apply {X Y : ChainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y)
    (x : X.homology n) : (homologyMap (-f) n).hom x = -(homologyMap f n).hom x := by
  rw [homologyMap_neg]
  rfl

/-- The homology of a sum of two complexes of modules is the product of their homologies. -/
noncomputable def homologyBiprodEquiv :
    (A ⊞ B : ChainComplex (ModuleCat.{u} R) ℤ).homology n ≃ₗ[R] A.homology n × B.homology n :=
  LinearEquiv.ofLinearMap
    ((homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom.prod (homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom)
    ((homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom.coprod
      (homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom)
    (LinearMap.prod_ext
      (LinearMap.ext fun x => Prod.ext (by simp [homologyMap_homologyMap])
        (by simp [homologyMap_homologyMap]))
      (LinearMap.ext fun x => Prod.ext (by simp [homologyMap_homologyMap])
        (by simp [homologyMap_homologyMap])))
    (LinearMap.ext fun x => by
      have h : (homologyMap (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : A ⊞ B ⟶ A ⊞ B)
          n).hom x = x := by
        rw [biprod.total, homologyMap_id]
        rfl
      rw [homologyMap_add] at h
      exact (congrArg₂ (· + ·) (homologyMap_homologyMap n _ _ x)
        (homologyMap_homologyMap n _ _ x)).trans h)

/-- The inverse of the isomorphism `homologyBiprodEquiv` on the first factor. -/
theorem homologyBiprodEquiv_symm_inl (x : A.homology n) :
    (homologyBiprodEquiv A B n).symm (x, 0) = (homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom x :=
  (congrArg (_ + ·) (map_zero (homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom)).trans (add_zero _)

/-- The inverse of the isomorphism `homologyBiprodEquiv` on the second factor. -/
theorem homologyBiprodEquiv_symm_inr (y : B.homology n) :
    (homologyBiprodEquiv A B n).symm (0, y) = (homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom y :=
  (congrArg (· + _) (map_zero (homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom)).trans (zero_add _)

end Biprod

variable (R : Type u) [CommRing R] (M : TopCat.{u})

/-- Restrictions of local homology compose. -/
theorem localHomologyRestrict_localHomologyRestrict {K L N : Set M} (h : K ⊆ L) (h' : L ⊆ N) (n : ℤ)
    (x : (relativeSingularHomologyFunctor R n).obj (pair M Nᶜ)) :
    localHomologyRestrict R M h n (localHomologyRestrict R M h' n x) =
      localHomologyRestrict R M (h.trans h') n x := by
  have e : localHomologyRestrict R M h' n ≫ localHomologyRestrict R M h n =
      localHomologyRestrict R M (h.trans h') n :=
    ((relativeSingularHomologyFunctor R n).map_comp _ _).symm.trans
      (congrArg _ (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)))
  exact congrArg (fun φ => φ.hom x) e

/-- The restriction of local homology is induced by the restriction of relative chains. -/
theorem localHomologyRestrict_eq_homologyMap {K L : Set M} (h : K ⊆ L) (n : ℤ) :
    localHomologyRestrict R M h n = HomologicalComplex.homologyMap
      (relativeChainsRestrict R M (Set.compl_subset_compl.2 h)) n := by
  have key : (coker _).map ((normalizedSingularChainFunctor R).mapArrow.map
      (pairRestrict M (Set.compl_subset_compl.2 h))) =
        relativeChainsRestrict R M (Set.compl_subset_compl.2 h) := by
    refine coequalizer.hom_ext ?_
    refine (cokernel.π_desc _ _ _).trans (Eq.trans ?_ (cokernel.π_desc _ _ _).symm)
    exact congrArg (· ≫ cokernel.π (inclusionChains R M Kᶜ))
      ((normalizedSingularChainFunctor R).map_id M)
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ n) key

/-- The first map of the sequence is the map induced on homology by the diagonal map of relative
chains. -/
theorem prod_localHomologyRestrict (K₁ K₂ : Set M) (n : ℤ) :
    (localHomologyRestrict R M (Set.subset_union_left : K₁ ⊆ K₁ ∪ K₂) n).hom.prod
        (localHomologyRestrict R M (Set.subset_union_right : K₂ ⊆ K₁ ∪ K₂) n).hom =
      (homologyBiprodEquiv _ _ n).toLinearMap ∘ₗ
      (HomologicalComplex.homologyMap (mayerVietorisShortComplex R M K₁ K₂).f n).hom := by
  have h₁ : localHomologyRestrict R M (Set.subset_union_left : K₁ ⊆ K₁ ∪ K₂) n =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R M K₁ K₂).f n ≫
        HomologicalComplex.homologyMap biprod.fst n := by
    rw [localHomologyRestrict_eq_homologyMap]
    exact (congrArg (HomologicalComplex.homologyMap · n) (biprod.lift_fst _ _).symm).trans
      (HomologicalComplex.homologyMap_comp _ _ n)
  have h₂ : localHomologyRestrict R M (Set.subset_union_right : K₂ ⊆ K₁ ∪ K₂) n =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R M K₁ K₂).f n ≫
        HomologicalComplex.homologyMap biprod.snd n := by
    rw [localHomologyRestrict_eq_homologyMap]
    exact (congrArg (HomologicalComplex.homologyMap · n) (biprod.lift_snd _ _).symm).trans
      (HomologicalComplex.homologyMap_comp _ _ n)
  rw [h₁, h₂]
  rfl

/-- The second map of the sequence is the map induced on homology by the difference map of
relative chains, followed by the comparison with the relative chains of `(M, M − K₁ ∩ K₂)`. -/
theorem coprod_localHomologyRestrict (K₁ K₂ : Set M) (n : ℤ) :
    (localHomologyRestrict R M (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁) n).hom.coprod
        (-(localHomologyRestrict R M (Set.inter_subset_right : K₁ ∩ K₂ ⊆ K₂) n).hom) =
      (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂) n).hom ∘ₗ
        (HomologicalComplex.homologyMap (mayerVietorisShortComplex R M K₁ K₂).g n).hom ∘ₗ
          (homologyBiprodEquiv _ _ n).symm.toLinearMap := by
  have h₁ : biprod.inl ≫ (mayerVietorisShortComplex R M K₁ K₂).g ≫
      mayerVietorisComparison R M K₁ K₂ =
        relativeChainsRestrict R M (Set.compl_subset_compl.2 Set.inter_subset_left) := by
    refine (biprod.inl_desc_assoc _ _ _).trans (coequalizer.hom_ext ?_)
    refine (cokernel.π_desc_assoc _ _ _ _).trans ?_
    refine Eq.trans ?_ (cokernel.π_desc _ _ _).symm
    exact (Category.assoc _ _ _).trans (congrArg (𝟙 _ ≫ ·) (cokernel.π_desc _ _ _))
  have h₂ : biprod.inr ≫ (mayerVietorisShortComplex R M K₁ K₂).g ≫
      mayerVietorisComparison R M K₁ K₂ =
        -relativeChainsRestrict R M (Set.compl_subset_compl.2 Set.inter_subset_right) := by
    refine (biprod.inr_desc_assoc _ _ _).trans ((Preadditive.neg_comp _ _).trans
      (congrArg Neg.neg (coequalizer.hom_ext ?_)))
    refine (cokernel.π_desc_assoc _ _ _ _).trans ?_
    refine Eq.trans ?_ (cokernel.π_desc _ _ _).symm
    exact (Category.assoc _ _ _).trans (congrArg (𝟙 _ ≫ ·) (cokernel.π_desc _ _ _))
  refine LinearMap.prod_ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun y => ?_)
  · have h := (homologyMap_homologyMap n (mayerVietorisShortComplex R M K₁ K₂).g
      (mayerVietorisComparison R M K₁ K₂) _).trans ((homologyMap_homologyMap n biprod.inl _ x).trans
        (homologyMap_congr n h₁ x))
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine (LinearMap.congr_fun (LinearMap.coprod_inl _ _) x).trans ?_
      rw [localHomologyRestrict_eq_homologyMap]
      rfl
    · exact congrArg _ (congrArg _ (homologyBiprodEquiv_symm_inl _ _ n x).symm)
  · have h := (homologyMap_homologyMap n (mayerVietorisShortComplex R M K₁ K₂).g
      (mayerVietorisComparison R M K₁ K₂) _).trans ((homologyMap_homologyMap n biprod.inr _ y).trans
        ((homologyMap_congr n h₂ y).trans (homologyMap_neg_apply n _ y)))
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine (LinearMap.congr_fun (LinearMap.coprod_inr _ _) y).trans ?_
      rw [localHomologyRestrict_eq_homologyMap]
      rfl
    · exact congrArg _ (congrArg _ (homologyBiprodEquiv_symm_inr _ _ n y).symm)

/-- **The relative Mayer–Vietoris sequence is exact.** -/
theorem exact_localHomology (K₁ K₂ : Set M) [QuasiIso (mayerVietorisComparison R M K₁ K₂)] (n : ℤ) :
    have δ := inv (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂) (n + 1)) ≫
      (mayerVietorisShortComplex_shortExact R M K₁ K₂).δ (n + 1) n rfl
    Function.Exact ((localHomologyRestrict R M (Set.subset_union_left : K₁ ⊆ K₁ ∪ K₂) n).hom.prod
        (localHomologyRestrict R M (Set.subset_union_right : K₂ ⊆ K₁ ∪ K₂) n).hom)
      ((localHomologyRestrict R M (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁) n).hom.coprod
        (-(localHomologyRestrict R M (Set.inter_subset_right : K₁ ∩ K₂ ⊆ K₂) n).hom)) ∧
    Function.Exact
      ((localHomologyRestrict R M (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁) (n + 1)).hom.coprod
        (-(localHomologyRestrict R M (Set.inter_subset_right : K₁ ∩ K₂ ⊆ K₂) (n + 1)).hom)) δ.hom ∧
    Function.Exact δ.hom
      ((localHomologyRestrict R M (Set.subset_union_left : K₁ ⊆ K₁ ∪ K₂) n).hom.prod
        (localHomologyRestrict R M (Set.subset_union_right : K₂ ⊆ K₁ ∪ K₂) n).hom) := by
  intro δ
  have hS := mayerVietorisShortComplex_shortExact R M K₁ K₂
  let κ (n : ℤ) := (asIso (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂)
    n)).toLinearEquiv
  have hδ : δ.hom ∘ₗ (κ (n + 1)).toLinearMap = (hS.δ (n + 1) n rfl).hom :=
    congrArg ModuleCat.Hom.hom (IsIso.hom_inv_id_assoc
      (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂) (n + 1))
      (hS.δ (n + 1) n rfl))
  have hg (n : ℤ) :
      (localHomologyRestrict R M (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁) n).hom.coprod
        (-(localHomologyRestrict R M (Set.inter_subset_right : K₁ ∩ K₂ ⊆ K₂) n).hom) ∘ₗ
          (homologyBiprodEquiv _ _ n).toLinearMap = (κ n).toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (mayerVietorisShortComplex R M K₁ K₂).g n).hom := by
    rw [coprod_localHomologyRestrict]
    refine LinearMap.ext fun x => ?_
    exact congrArg _ (congrArg _ ((homologyBiprodEquiv _ _ n).symm_apply_apply x))
  refine ⟨?_, ?_, ?_⟩
  · have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₂ n)
    exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl R _)
      (prod_localHomologyRestrict R M K₁ K₂ n) (hg n) h
  · have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₃ (n + 1) n rfl)
    exact Function.Exact.of_ladder_linearEquiv_of_exact (e₃ := LinearEquiv.refl R _)
      (f₂₃ := (hS.δ (n + 1) n rfl).hom) (hg (n + 1)) hδ h
  · have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₁ (n + 1) n rfl)
    exact Function.Exact.of_ladder_linearEquiv_of_exact (e₂ := LinearEquiv.refl R _)
      hδ (prod_localHomologyRestrict R M K₁ K₂ n) h

/-- For disjoint closed sets the local homology along the union is the product. -/
theorem bijective_prod_localHomologyRestrict {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (h : Disjoint K₁ K₂) (n : ℤ) : Function.Bijective
      ((localHomologyRestrict R M (Set.subset_union_left : K₁ ⊆ K₁ ∪ K₂) n).hom.prod
        (localHomologyRestrict R M (Set.subset_union_right : K₂ ⊆ K₁ ∪ K₂) n).hom) := by
  have hs (i : ℤ) := ModuleCat.subsingleton_of_isZero
    (isZero_relativeSingularHomologyFunctor_obj_pair_of_forall_mem R (K₁ ∩ K₂)ᶜ
      (fun p hp => Set.disjoint_left.1 h hp.1 hp.2) i)
  have := quasiIso_mayerVietorisComparison R M h₁ h₂
  obtain ⟨e₁, -, e₃⟩ := exact_localHomology R M K₁ K₂ n
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => (e₁ y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨z, rfl⟩ := (e₃ x).1 hx
  exact (congrArg _ ((hs (n + 1)).elim z 0)).trans (map_zero _)

/-- The connecting homomorphism of a short exact sequence whose terms receive maps from a complex
`C`, on the class of a chain `c` of `C` whose boundary is the sum of a chain in the kernel of `u`
and a chain `a₂`. The third term is replaced by a quasi-isomorphic complex `T`. -/
theorem comp_homologyπ_comp_inv_comp_δ {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {S : ShortComplex (ChainComplex 𝒜 ℤ)} (hS : S.ShortExact) {C C₁ C₂ T : ChainComplex 𝒜 ℤ}
    {i₁ : C₁ ⟶ C} {i₂ : C₂ ⟶ C} {p : C ⟶ S.X₁} {u : C ⟶ S.X₂} (φ : S.X₃ ⟶ T) [QuasiIso φ]
    (h₁ : i₁ ≫ u = 0) (h₂ : i₂ ≫ p ≫ S.f = i₂ ≫ u) {n : ℤ} {Z : 𝒜} {c : Z ⟶ C.X (n + 1)}
    {a₁ : Z ⟶ C₁.X n} {a₂ : Z ⟶ C₂.X n} (hc : c ≫ C.d (n + 1) n = a₁ ≫ i₁.f n + a₂ ≫ i₂.f n)
    {z : Z ⟶ T.cycles (n + 1)} (hz : z ≫ T.iCycles (n + 1) = c ≫ (u ≫ S.g ≫ φ).f (n + 1))
    {w : Z ⟶ S.X₁.cycles n} (hw : w ≫ S.X₁.iCycles n = a₂ ≫ (i₂ ≫ p).f n) :
    z ≫ T.homologyπ (n + 1) ≫ inv (HomologicalComplex.homologyMap φ (n + 1)) ≫
      hS.δ (n + 1) n rfl = w ≫ S.X₁.homologyπ n := by
  have hx : (a₂ ≫ (i₂ ≫ p).f n) ≫ S.f.f n = (c ≫ u.f (n + 1)) ≫ S.X₂.d (n + 1) n := by
    have e₁ := congrArg (fun φ => a₁ ≫ φ.f n) h₁
    have e₂ := congrArg (fun φ => a₂ ≫ φ.f n) h₂
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero] at e₁ e₂
    rw [HomologicalComplex.comp_f, Category.assoc, Category.assoc, e₂, Category.assoc, u.comm,
      ← Category.assoc c, hc, Preadditive.add_comp, Category.assoc, e₁, Category.assoc, zero_add]
  have hd : (c ≫ (u ≫ S.g).f (n + 1)) ≫ S.X₃.d (n + 1) n = 0 := by
    rw [HomologicalComplex.comp_f, Category.assoc, Category.assoc, S.g.comm, ← Category.assoc (u.f _),
      ← Category.assoc c, ← Category.assoc c, ← hx, Category.assoc, ← HomologicalComplex.comp_f,
      S.zero, HomologicalComplex.zero_f, comp_zero]
  have h := hS.δ_eq (n + 1) n rfl _ hd (c ≫ u.f (n + 1))
    (by rw [Category.assoc, ← HomologicalComplex.comp_f]) _ hx _ rfl
  have hz' : z = S.X₃.liftCycles _ n (by simp) hd ≫ HomologicalComplex.cyclesMap φ (n + 1) := by
    rw [← cancel_mono (T.iCycles (n + 1)), hz, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, Category.assoc, ← HomologicalComplex.comp_f,
      Category.assoc]
  rw [hz', Category.assoc, ← HomologicalComplex.homologyπ_naturality_assoc, IsIso.hom_inv_id_assoc]
  refine h.trans (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (S.X₁.iCycles n), hw, HomologicalComplex.liftCycles_i]

/-- **The connecting homomorphism on chains.** Let `c` be a chain of `M` whose boundary is the sum
of a chain `a₁` of `M − K₁` and a chain `a₂` of `M − K₂`. The connecting homomorphism sends the
class of `c` in the homology of `(M, M − K₁ ∩ K₂)` to the class of `a₂` in the homology of
`(M, M − K₁ ∪ K₂)`. Chains are given by morphisms from a module `Z`. -/
theorem comp_homologyπ_comp_δ (K₁ K₂ : Set M) [QuasiIso (mayerVietorisComparison R M K₁ K₂)] (n : ℤ)
    {Z : ModuleCat.{u} R} (c : Z ⟶ ((normalizedSingularChainFunctor R).obj M).X (n + 1))
    (a₁ : Z ⟶ ((normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ)).X n)
    (a₂ : Z ⟶ ((normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ)).X n)
    (hc : c ≫ ((normalizedSingularChainFunctor R).obj M).d (n + 1) n =
      a₁ ≫ (inclusionChains R M K₁ᶜ).f n + a₂ ≫ (inclusionChains R M K₂ᶜ).f n)
    (z : Z ⟶ (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).cycles (n + 1))
    (hz : z ≫ (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).iCycles (n + 1) =
      c ≫ (cokernel.π (inclusionChains R M (K₁ ∩ K₂)ᶜ)).f (n + 1))
    (w : Z ⟶ (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).cycles n)
    (hw : w ≫ (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).iCycles n =
      a₂ ≫ (inclusionChains R M K₂ᶜ ≫ cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n) :
    have δ := inv (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂) (n + 1)) ≫
      (mayerVietorisShortComplex_shortExact R M K₁ K₂).δ (n + 1) n rfl
    z ≫ (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).homologyπ (n + 1) ≫ δ =
      w ≫ (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).homologyπ n := by
  have hr {K : Set M} (h : K ⊆ K₁ ∪ K₂) : inclusionChains R M K₂ᶜ ≫
      cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ) ≫ relativeChainsRestrict R M
        (Set.compl_subset_compl.2 h) = inclusionChains R M K₂ᶜ ≫ cokernel.π (inclusionChains R M Kᶜ) :=
    congrArg (_ ≫ ·) ((cokernel.π_desc _ _ _).trans (Category.id_comp _))
  have hu : cokernel.π (inclusionChains R M (K₁ ∩ K₂)ᶜ) = (cokernel.π (inclusionChains R M K₁ᶜ) ≫
      biprod.inl) ≫ (mayerVietorisShortComplex R M K₁ K₂).g ≫
        mayerVietorisComparison R M K₁ K₂ := by
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (cokernel.π _ ≫ ·) (biprod.inl_desc_assoc _ _ _)).trans ?_
    refine (cokernel.π_desc_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (Category.id_comp _).trans (cokernel.π_desc _ _ _)
  refine comp_homologyπ_comp_inv_comp_δ
    (mayerVietorisShortComplex_shortExact R M K₁ K₂)
    (i₁ := inclusionChains R M K₁ᶜ) (i₂ := inclusionChains R M K₂ᶜ)
    (p := cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ))
    (u := cokernel.π (inclusionChains R M K₁ᶜ) ≫ biprod.inl)
    (mayerVietorisComparison R M K₁ K₂) ?_ ?_ hc
    (hz.trans (congrArg (c ≫ HomologicalComplex.Hom.f · (n + 1)) hu)) hw
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ biprod.inl)
      (cokernel.condition _)).trans zero_comp)
  · refine biprod.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (biprod.lift_fst _ _)))).trans ((hr Set.subset_union_left).trans ?_))
      exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        biprod.inl_fst).trans (Category.comp_id _)))).symm.trans (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (biprod.lift_snd _ _)))).trans ((hr Set.subset_union_right).trans ?_))
      refine (cokernel.condition _).trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
      exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        biprod.inl_snd).trans comp_zero))).trans comp_zero

/-- The connecting homomorphism on chains, for elements: see `comp_homologyπ_comp_δ`. -/
theorem δ_homologyπ (K₁ K₂ : Set M) [QuasiIso (mayerVietorisComparison R M K₁ K₂)] (n : ℤ)
    {c : ((normalizedSingularChainFunctor R).obj M).X (n + 1)}
    {a₁ : ((normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ)).X n}
    {a₂ : ((normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ)).X n}
    (hc : ((normalizedSingularChainFunctor R).obj M).d (n + 1) n c =
      (inclusionChains R M K₁ᶜ).f n a₁ + (inclusionChains R M K₂ᶜ).f n a₂)
    {z : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).cycles (n + 1)}
    (hz : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).iCycles (n + 1) z =
      (cokernel.π (inclusionChains R M (K₁ ∩ K₂)ᶜ)).f (n + 1) c)
    {w : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).cycles n}
    (hw : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).iCycles n w =
      (cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n ((inclusionChains R M K₂ᶜ).f n a₂)) :
    (inv (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂) (n + 1)) ≫
      (mayerVietorisShortComplex_shortExact R M K₁ K₂).δ (n + 1) n rfl).hom
        ((relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).homologyπ (n + 1) z) =
      (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).homologyπ n w := by
  have he {N N' : ModuleCat.{u} R} (g : N ⟶ N') (x : N) :
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R N x) ≫ g).hom (1 : R) = g x :=
    congrArg g (one_smul R x)
  have h := comp_homologyπ_comp_δ R M K₁ K₂ n (Z := ModuleCat.of R R)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ a₁))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ a₂))
    (ModuleCat.hom_ext (LinearMap.ext_ring ((he _ c).trans
      (hc.trans (congrArg₂ (· + ·) (he _ a₁) (he _ a₂)).symm))))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z))
    (ModuleCat.hom_ext (LinearMap.ext_ring ((he _ z).trans (hz.trans (he _ c).symm))))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ w))
    (ModuleCat.hom_ext (LinearMap.ext_ring ((he _ w).trans (hw.trans
      (he ((inclusionChains R M K₂ᶜ ≫ cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n) a₂).symm))))
  exact (he _ z).symm.trans ((congrArg (fun φ => φ.hom (1 : R)) h).trans (he _ w))

/-- An element of the kernel of the quotient map of a map of complexes is in its range. -/
theorem exists_f_eq_of_cokernelπ_eq_zero {C D : ChainComplex (ModuleCat.{u} R) ℤ} (f : C ⟶ D) {n : ℤ}
    {y : D.X n} (hy : (cokernel.π f).f n y = 0) : ∃ x, f.f n x = y := by
  have h := (ShortComplex.exact_cokernel f).map (HomologicalComplex.eval _ _ n)
  exact (ShortComplex.moduleCat_exact_iff _).1 h y hy

/-- An element of a complex of modules with zero differential comes from a cycle. -/
theorem exists_iCycles_eq {C : ChainComplex (ModuleCat.{u} R) ℤ} {n : ℤ} {y : C.X n}
    (hy : C.d n (n - 1) y = 0) : ∃ z, C.iCycles n z = y := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X n) y) ≫ C.d n (n - 1) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext_ring ((congrArg (C.d n (n - 1)) (one_smul R y)).trans hy))
  refine ⟨C.liftCycles _ (n - 1) (by simp) h (1 : R), ?_⟩
  exact (congrArg (fun φ => φ.hom (1 : R)) (C.liftCycles_i _ (n - 1) (by simp) h)).trans
    (one_smul R y)

/-- Commutation of a map of complexes of modules with the differentials, on elements. -/
theorem d_f_apply {C D : ChainComplex (ModuleCat.{u} R) ℤ} (f : C ⟶ D) (i j : ℤ) (x : C.X i) :
    D.d i j (f.f i x) = f.f j (C.d i j x) :=
  congrArg (fun φ => φ.hom x) (f.comm i j)

/-- A composite of maps of complexes of modules, on elements. -/
theorem f_f_apply {X Y Z : ChainComplex (ModuleCat.{u} R) ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) (n : ℤ) (x : X.X n) : g.f n (f.f n x) = k.f n x :=
  congrArg (fun φ : X ⟶ Z => (φ.f n).hom x) h

/-- The square of the differential of a complex of modules is zero, on elements. -/
theorem d_d_apply (C : ChainComplex (ModuleCat.{u} R) ℤ) (i j k : ℤ) (x : C.X i) :
    C.d j k (C.d i j x) = 0 :=
  congrArg (fun φ => φ.hom x) (C.d_comp_d i j k)

/-- An element of a complex of modules is zero if two jointly injective maps of complexes send it to
zero. -/
theorem eq_zero_of_mono_lift {X A B : ChainComplex (ModuleCat.{u} R) ℤ} {f : X ⟶ A} {g : X ⟶ B}
    (h : Mono (biprod.lift f g)) {n : ℤ} {y : X.X n} (hf : f.f n y = 0) (hg : g.f n y = 0) :
    y = 0 := by
  refine (ModuleCat.mono_iff_injective ((biprod.lift f g).f n)).1 inferInstance ?_
  have h₁ := congrArg (fun φ : X ⟶ A ⊞ B => (φ.f n).hom y) (biprod.lift_eq (f := f) (g := g))
  refine h₁.trans (Eq.trans ?_ (map_zero _).symm)
  exact (congrArg₂ (fun a b => (biprod.inl : A ⟶ A ⊞ B).f n a + (biprod.inr : B ⟶ A ⊞ B).f n b)
    hf hg).trans (by rw [map_zero, map_zero, add_zero])

/-- Every class of the homology of `(M, M − K₁ ∩ K₂)` is the class of a chain `c` whose boundary is
the sum of a chain `a₁` of `M − K₁` and a chain `a₂` of `M − K₂`, and `a₂` is a cycle modulo
`M − K₁ ∪ K₂`. -/
theorem exists_chain (K₁ K₂ : Set M) [QuasiIso (mayerVietorisComparison R M K₁ K₂)] (n : ℤ)
    (x : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).homology (n + 1)) :
    ∃ (c : ((normalizedSingularChainFunctor R).obj M).X (n + 1))
      (a₁ : ((normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ)).X n)
      (a₂ : ((normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ)).X n)
      (z : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).cycles (n + 1))
      (w : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).cycles n),
      ((normalizedSingularChainFunctor R).obj M).d (n + 1) n c =
        (inclusionChains R M K₁ᶜ).f n a₁ + (inclusionChains R M K₂ᶜ).f n a₂ ∧
      (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).iCycles (n + 1) z =
        (cokernel.π (inclusionChains R M (K₁ ∩ K₂)ᶜ)).f (n + 1) c ∧
      (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).iCycles n w =
        (cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n ((inclusionChains R M K₂ᶜ).f n a₂) ∧
      (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).homologyπ (n + 1) z = x := by
  let C := (normalizedSingularChainFunctor R).obj M
  let φ := mayerVietorisComparison R M K₁ K₂
  let S := mayerVietorisShortComplex R M K₁ K₂
  let q : C ⟶ S.X₃ := cokernel.π (sumChainsMap R M K₁ᶜ K₂ᶜ)
  have hq : Epi (q.f (n + 1)) := by
    have : Epi q := inferInstanceAs (Epi (cokernel.π (sumChainsMap R M K₁ᶜ K₂ᶜ)))
    infer_instance
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap φ (n + 1))).1
    inferInstance x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ (n + 1))).1 inferInstance y
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (q.f (n + 1))).1 inferInstance
    (S.X₃.iCycles (n + 1) z)
  have hd : q.f n (C.d (n + 1) n c) = 0 := by
    rw [← d_f_apply, hc]
    exact congrArg (fun φ => φ.hom z) (S.X₃.iCycles_d (n + 1) n)
  obtain ⟨b, hb⟩ := exists_f_eq_of_cokernelπ_eq_zero R (sumChainsMap R M K₁ᶜ K₂ᶜ) hd
  let a₁ := (biprod.fst : (normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ) ⊞
    (normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ) ⟶ _).f n b
  let a₂ := (biprod.snd : (normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ) ⊞
    (normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ) ⟶ _).f n b
  have hb' : C.d (n + 1) n c = (inclusionChains R M K₁ᶜ).f n a₁ + (inclusionChains R M K₂ᶜ).f n a₂ := by
    refine hb.symm.trans ?_
    exact congrArg (fun φ => (φ.f n).hom b) (biprod.desc_eq
      (f := inclusionChains R M K₁ᶜ) (g := inclusionChains R M K₂ᶜ))
  have hw : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).d n (n - 1)
      ((cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n ((inclusionChains R M K₂ᶜ).f n a₂)) = 0 := by
    have hr {K : Set M} (h : K ⊆ K₁ ∪ K₂) (t : C.X (n - 1)) :
        (relativeChainsRestrict R M (Set.compl_subset_compl.2 h)).f (n - 1)
          ((cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f (n - 1) t) =
        (cokernel.π (inclusionChains R M Kᶜ)).f (n - 1) t :=
      f_f_apply R ((cokernel.π_desc _ _ _).trans (Category.id_comp _)) _ t
    have hi (K : Set M) (t : ((normalizedSingularChainFunctor R).obj (of ↥Kᶜ)).X (n - 1)) :
        (cokernel.π (inclusionChains R M Kᶜ)).f (n - 1) ((inclusionChains R M Kᶜ).f (n - 1) t) = 0 :=
      f_f_apply R (cokernel.condition (inclusionChains R M Kᶜ)) _ t
    have hs (t : C.X (n - 1)) (h₁ : (cokernel.π (inclusionChains R M K₁ᶜ)).f (n - 1) t = 0)
        (h₂ : (cokernel.π (inclusionChains R M K₂ᶜ)).f (n - 1) t = 0) :
        (cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f (n - 1) t = 0 :=
      eq_zero_of_mono_lift R (mayerVietorisShortComplex_shortExact R M K₁ K₂).mono_f
        ((hr Set.subset_union_left t).trans h₁) ((hr Set.subset_union_right t).trans h₂)
    refine (d_f_apply R _ _ _ _).trans (hs _ ?_ ?_)
    · have h := congrArg (C.d n (n - 1)) hb'
      rw [d_d_apply, map_add] at h
      rw [← neg_eq_of_add_eq_zero_right h.symm, map_neg, neg_eq_zero]
      exact (congrArg _ (d_f_apply R _ _ _ a₁)).trans (hi K₁ _)
    · exact (congrArg _ (d_f_apply R _ _ _ a₂)).trans (hi K₂ _)
  obtain ⟨w, hw⟩ := exists_iCycles_eq R hw
  refine ⟨c, a₁, a₂, HomologicalComplex.cyclesMap φ (n + 1) z, w, hb', ?_, hw, ?_⟩
  · refine (congrArg (fun ψ => ψ.hom z) (HomologicalComplex.cyclesMap_i φ (n + 1))).trans
      ((congrArg (φ.f (n + 1)) hc.symm).trans ?_)
    exact f_f_apply R (cokernel.π_desc (sumChainsMap R M K₁ᶜ K₂ᶜ) _ _) _ c
  · exact (congrArg (fun ψ => ψ.hom z) (HomologicalComplex.homologyπ_naturality φ (n + 1))).symm.trans hy

end Published2.RelativeMayerVietoris
