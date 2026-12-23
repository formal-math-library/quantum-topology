import Canon.Lemmas.GeometricCanonicalBasis.Lattice.Frames
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.PullbackComp

/-!
# Congruent frames on finite coverings

Let `F` be a sheaf of `ℚ̄_ℓ`-modules on `X` with a basis on `Y` and let `f : Y ⟶ X` factor over
`v : X' ⟶ X`. The inverse image of `F` on `X'` has congruent frames if the transition matrices
between local bases of `F` and the given one are congruent at the points with the same image in
`X'`.

## Main results

* `IsLocalBasis.map`: isomorphisms preserve local bases.
* `exists_congruentFrames_pullback`: congruent frames on `X'`.
-/

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type (v + 1)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v + 1}} {M N : SheafOfModules.{v + 1} R} {I : Type*} [Fintype I] {V₀ : C}
  {e : I → M.val.obj (op V₀)}

/-- Morphisms of sheaves preserve linear combinations. -/
theorem app_sum_smul (φ : M ⟶ N) {U : C} (g : U ⟶ V₀) (a : I → R.obj.obj (op U)) :
    φ.val.app (op U) (∑ i, a i • restrictHom M g (e i)) =
      ∑ i, a i • restrictHom N g (φ.val.app (op V₀) (e i)) := by
  refine (map_sum (φ.val.app (op U)).hom _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact ((φ.val.app (op U)).hom.map_smul (a i) _).trans
    (congrArg (a i • ·) (PresheafOfModules.naturality_apply φ.val g.op (e i)))

/-- Isomorphisms preserve local bases. -/
theorem IsLocalBasis.map (he : IsLocalBasis e) (φ : M ≅ N) :
    IsLocalBasis fun i ↦ φ.hom.val.app (op V₀) (e i) := by
  refine isLocalBasis_iff.2 fun U g ↦ ?_
  have h₁ : Function.Bijective (φ.hom.val.app (op U)) :=
    ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation R (op U)).map φ.hom)
  convert h₁.comp (isLocalBasis_iff.1 he g) using 1
  exact funext fun a ↦ (app_sum_smul φ.hom g a).symm

/-- Isomorphisms preserve coordinates. -/
theorem IsLocalBasis.coord_map (he : IsLocalBasis e) (φ : M ≅ N) {U : C} (g : U ⟶ V₀)
    (s : M.val.obj (op U)) : (he.map φ).coord g (φ.hom.val.app (op U) s) = he.coord g s :=
  (he.map φ).coord_eq g ((app_sum_smul φ.hom g _).symm.trans (congrArg _ (he.sum_coord g s)))

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X X' Y : Scheme.{u}} {f : Y ⟶ X} {F : AdicSheaf ℓ X} {I : Type*}
  [Fintype I] [DecidableEq I]
  {e : I → ((AdicSheaf.pullback ℓ f).obj F).val.obj (op (.mk (𝟙 Y)))}
  (he : IsLocalBasis e) {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}

omit [DecidableEq I] in
/-- Isomorphisms preserve the values of coordinates. -/
theorem IsLocalBasis.value_map {F G : AdicSheaf ℓ X} {V₀ : X.ProEt} {e : I → F.val.obj (op V₀)}
    (he : IsLocalBasis e) (φ : F ≅ G) {V : X.ProEt} (g : V ⟶ V₀) (x : V.left)
    (s : F.val.obj (op V)) :
    (he.map φ).value g x (φ.hom.val.app (op V) s) = he.value g x s :=
  congrArg (fun a : I → (coefficientSheaf ℓ X).obj.obj (op V) ↦ fun i ↦ coefficientValue (a i) x)
    (he.coord_map φ g s)

omit [DecidableEq I] in
/-- Transition matrices do not change under inverse images. -/
theorem IsLocalBasis.matrix_pullbackMap (f' : Y ⟶ X') (v : X' ⟶ X)
    {e : I → ((AdicSheaf.pullback ℓ (f' ≫ v)).obj F).val.obj (op (.mk (𝟙 Y)))}
    (he : IsLocalBasis e) {U : X.ProEt} (m : I → F.val.obj (op U))
    (y : ((proEtBaseChange f').obj ((proEtBaseChange v).obj U)).left) :
    (he.map ((AdicSheaf.pullbackComp ℓ f' v).app F).symm).matrix (f := f')
      (fun i ↦ F.pullbackMap v (𝟙 _) (m i)) y =
        he.matrix m (((proEtBaseChangeComp f' v).inv.app U).left y) := by
  refine congrArg Matrix.of (funext fun i ↦ ?_)
  let φ := (AdicSheaf.pullbackComp ℓ f' v).app F
  have h₁ := F.pullbackComp_pullbackMap f' v (𝟙 _) (𝟙 _) (m i)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    ← Category.comp_id ((proEtBaseChangeComp f' v).inv.app U), ← F.restrict_pullbackMap] at h₁
  have h₂ := congrArg (φ.inv.val.app _) h₁
  have h₃ (s : ((AdicSheaf.pullback ℓ v ⋙ AdicSheaf.pullback ℓ f').obj F).val.obj
      (op ((proEtBaseChange f').obj ((proEtBaseChange v).obj U)))) :
      φ.inv.val.app _ (φ.hom.val.app _ s) = s :=
    congrArg (fun ψ : (AdicSheaf.pullback ℓ v ⋙ AdicSheaf.pullback ℓ f').obj F ⟶ _ ↦
      ψ.val.app _ s) φ.hom_inv_id
  refine (congrArg _ ((h₃ _).symm.trans h₂)).trans ((he.value_map φ.symm _ _ _).trans ?_)
  rw [he.value_proEtToTop_restrict]

/-- The inverse image of an open subset under a morphism of the pro-étale site maps to it. -/
noncomputable def proEtOpenHom {V W : X.ProEt} (a : W ⟶ V) (O : V.left.Opens) :
    proEtOpen W (a.left ⁻¹ᵁ O) ⟶ proEtOpen V O :=
  MorphismProperty.Over.homMk (a.left ∣_ O) (by
    refine (morphismRestrict_ι_assoc a.left O V.hom).trans ?_
    exact congrArg (fun b ↦ (a.left ⁻¹ᵁ O).ι ≫ b) (Over.w a.hom))

/-- If the transition matrices are congruent at the points with the same image in `X'`, then the
inverse image of the sheaf on `X'` has congruent frames. -/
theorem exists_congruentFrames_pullback (f' : Y ⟶ X') (v : X' ⟶ X) (hf : f' ≫ v = f)
    [UniversallyClosed f'] [Surjective f'] {J : Type*} {U : J → X.ProEt}
    (hU : (Scheme.ProEt.topology X).CoversTop U) (m : ∀ j, I → F.val.obj (op (U j)))
    (hm : ∀ j y i i', he.matrix (m j) y i i' ∈ E)
    (hE : ∀ j (q : ((proEtBaseChange f).obj (U j)).left ⟶ ((proEtBaseChange v).obj (U j)).left),
      q ≫ proEtBaseChangeFst v (U j) = proEtBaseChangeFst f (U j) →
      q ≫ ((proEtBaseChange v).obj (U j)).hom = ((proEtBaseChange f).obj (U j)).hom ≫ f' →
      ∀ y y', q y = q y' → IsCongruent E ((he.matrix (m j) y)⁻¹ * he.matrix (m j) y')) :
    Nonempty (CongruentFrames E ((AdicSheaf.pullback ℓ v).obj F) I) := by
  subst hf
  let he' := he.map ((AdicSheaf.pullbackComp ℓ f' v).app F).symm
  refine ⟨he'.congruentFrames (f := f') fun V ↦ ?_⟩
  let S : Sieve V :=
    { arrows := fun W _ ↦ ∃ n : I → ((AdicSheaf.pullback ℓ v).obj F).val.obj (op W),
        ∀ y, IsCongruent E (he'.matrix (f := f') n y)
      downward_closed := fun {W W'} _ ⟨n, hn⟩ g ↦ ⟨fun i ↦ restrictHom _ g (n i), fun y ↦ by
        rw [he'.matrix_restrict]
        exact hn _⟩ }
  refine ⟨S, (Scheme.ProEt.topology X').transitive (coversTop_proEtBaseChange v hU V) S ?_,
    fun W g hg ↦ hg⟩
  rintro W k ⟨j, ⟨a⟩⟩
  let c := proEtBaseChangeComp f' v
  let q := (c.hom.app (U j)).left ≫ proEtBaseChangeFst f' ((proEtBaseChange v).obj (U j))
  let m' (i : I) := F.pullbackMap v (𝟙 _) (m j i)
  have hm' (y i i') : he'.matrix (f := f') m' y i i' ∈ E := by
    rw [he.matrix_pullbackMap]
    exact hm _ _ _ _
  have hE' (y y') (h : proEtBaseChangeFst f' ((proEtBaseChange v).obj (U j)) y =
      proEtBaseChangeFst f' ((proEtBaseChange v).obj (U j)) y') :
      IsCongruent E ((he'.matrix (f := f') m' y)⁻¹ * he'.matrix (f := f') m' y') := by
    rw [he.matrix_pullbackMap, he.matrix_pullbackMap]
    refine hE j q ?_ ?_ _ _ ?_
    · exact (Category.assoc _ _ _).trans (proEtBaseChangeComp_hom_app_left_fst_fst f' v (U j))
    · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg _ pullback.condition) ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f') (Over.w (c.hom.app (U j)).hom))
    · have h₁ (z) : q ((c.inv.app (U j)).left z) =
          proEtBaseChangeFst f' ((proEtBaseChange v).obj (U j)) z :=
        congrArg (fun b : (proEtBaseChange f').obj ((proEtBaseChange v).obj (U j)) ⟶ _ ↦
          proEtBaseChangeFst f' ((proEtBaseChange v).obj (U j)) (b.left z))
          (c.inv_hom_id_app (U j))
      exact (h₁ y).trans (h.trans (h₁ y').symm)
  choose y hy using (proEtBaseChangeFst f' ((proEtBaseChange v).obj (U j))).surjective
  choose O n hO hn using fun w ↦ he'.exists_isCongruent_matrix hm' hE' (y (a.left w))
  refine mem_topology_of_opens (fun w ↦ a.left ⁻¹ᵁ O w) (fun w ↦ ⟨w, ?_⟩) _ fun w ↦
    ⟨fun i ↦ restrictHom _ (proEtOpenHom a (O w)) (n w i), fun y ↦ ?_⟩
  · have h := hO w
    rwa [hy] at h
  · rw [he'.matrix_restrict]
    exact hn _ _

end ComparisonTheorems.GeometricCanonicalBasis
