import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Homotopy fibre products of complete Segal spaces

The levelwise homotopy fibre product of two maps of complete Segal spaces is a complete Segal
space (`isCompleteSegalSpace_hoPullbackFunctor`): an arrow of it is invertible exactly when its
two components are, so that its space of invertible arrows is the homotopy fibre product of the
spaces of invertible arrows (`isIso_subcomplex_lift_hoPullback_map`), and homotopy fibre
products of Kan complexes are invariant under weak homotopy equivalences. Hence complete Segal
spaces are closed under isomorphisms and levelwise products, and the completeness condition
`SatisfiesCSS` at a place of n-uple simplicial spaces is closed under levelwise homotopy fibre
products and products.  Complete n-fold Segal spaces are closed under isomorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

section PathRestriction

variable {X : SimplicialObject SSet.{u}} {K : SSet.{u}}

/-- Every vertex of the cylinder `Δ[1] ⊗ K` lies on one of its two ends. -/
theorem exists_eq_incl_app (t : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌) :
    ∃ (i : Fin 2) (k : K _⦋0⦌), t = (pathSpace.incl K i).app (op ⦋0⦌) k := by
  refine ⟨SSet.stdSimplex.obj₀Equiv t.1, t.2, ?_⟩
  refine Prod.ext ?_ rfl
  change t.1 = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv t.1)) :
    K ⟶ Δ[1]).app (op ⦋0⦌) t.2
  rw [const_app_vertex, Equiv.symm_apply_apply]

/-- A family of paths of arrows of a simplicial space whose two end points are invertible arrows
is a family of paths in the space of invertible arrows. -/
theorem exists_comp_map_invSpace_ι_eq (p : K ⟶ pathSpace (X _⦋1⦌))
    (h : ∀ (i : Fin 2) (k : K _⦋0⦌),
      IsInvertible X ((p ≫ pathSpace.ev (X _⦋1⦌) i).app (op ⦋0⦌) k)) :
    ∃ p' : K ⟶ pathSpace (invSpace X : SSet.{u}),
      p' ≫ (ihom Δ[1]).map (invSpace X).ι = p := by
  have hr : SSet.Subcomplex.range (MonoidalClosed.uncurry p) ≤ invSpace X := by
    refine range_le_invSpace _ fun t => ?_
    obtain ⟨i, k, rfl⟩ := exists_eq_incl_app t
    have hik := h i k
    rwa [pathSpace.comp_ev] at hik
  refine ⟨MonoidalClosed.curry (SSet.Subcomplex.lift _ hr), ?_⟩
  rw [← MonoidalClosed.curry_natural_right, SSet.Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]

end PathRestriction

section Restriction

variable {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {SX : X.Subcomplex} {SY : Y.Subcomplex}
  {SZ : Z.Subcomplex}

/-- Homotopy fibre products of simplicial subsets. Let `SX`, `SY`, `SZ` be simplicial subsets of
`X`, `Y`, `Z` to which `f : X ⟶ Z` and `g : Y ⟶ Z` restrict, and `SW` a simplicial subset of the
homotopy fibre product of `f` and `g` that contains the image of the homotopy fibre product of
the restrictions. If the components in `X` and `Y` of the simplices of `SW` lie in `SX` and `SY`
and their paths are paths in `SZ`, then the homotopy fibre product of the restrictions maps
isomorphically onto `SW`. -/
theorem isIso_subcomplex_lift_hoPullback_map (SW : (hoPullback f g).Subcomplex)
    {f' : (SX : SSet.{u}) ⟶ (SZ : SSet.{u})} {g' : (SY : SSet.{u}) ⟶ (SZ : SSet.{u})}
    (hf' : f' ≫ SZ.ι = SX.ι ≫ f) (hg' : g' ≫ SZ.ι = SY.ι ≫ g)
    (h : SSet.Subcomplex.range (hoPullback.map SX.ι SY.ι SZ.ι hf' hg') ≤ SW)
    (ha : SSet.Subcomplex.range (SW.ι ≫ hoPullback.fst f g) ≤ SX)
    (hb : SSet.Subcomplex.range (SW.ι ≫ hoPullback.snd f g) ≤ SY)
    (p : (SW : SSet.{u}) ⟶ pathSpace (SZ : SSet.{u}))
    (hp : p ≫ (ihom Δ[1]).map SZ.ι = SW.ι ≫ hoPullback.path f g) :
    IsIso (SSet.Subcomplex.lift _ h) := by
  have ha' : SSet.Subcomplex.lift _ ha ≫ SX.ι = SW.ι ≫ hoPullback.fst f g :=
    SSet.Subcomplex.lift_ι _ _
  have hb' : SSet.Subcomplex.lift _ hb ≫ SY.ι = SW.ι ≫ hoPullback.snd f g :=
    SSet.Subcomplex.lift_ι _ _
  generalize SSet.Subcomplex.lift _ ha = a at ha'
  generalize SSet.Subcomplex.lift _ hb = b at hb'
  have h₀ : a ≫ f' = p ≫ pathSpace.ev _ 0 := by
    rw [← cancel_mono SZ.ι, Category.assoc, hf', reassoc_of% ha', hoPullback.condition₀,
      ← reassoc_of% hp, pathSpace.map_ev, Category.assoc]
  have h₁ : b ≫ g' = p ≫ pathSpace.ev _ 1 := by
    rw [← cancel_mono SZ.ι, Category.assoc, hg', reassoc_of% hb', hoPullback.condition₁,
      ← reassoc_of% hp, pathSpace.map_ev, Category.assoc]
  have : Mono ((ihom Δ[1]).map SZ.ι) := inferInstance
  refine ⟨hoPullback.mk a b p h₀ h₁, ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, Category.id_comp, ← cancel_mono SX.ι,
        Category.assoc, ha', SSet.Subcomplex.lift_ι_assoc, hoPullback.map_fst]
    · rw [Category.assoc, hoPullback.mk_snd, Category.id_comp, ← cancel_mono SY.ι,
        Category.assoc, hb', SSet.Subcomplex.lift_ι_assoc, hoPullback.map_snd]
    · rw [Category.assoc, hoPullback.mk_path, Category.id_comp,
        ← cancel_mono ((ihom Δ[1]).map SZ.ι), Category.assoc, hp,
        SSet.Subcomplex.lift_ι_assoc, hoPullback.map_path]
  · rw [← cancel_mono SW.ι, Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, ha']
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, hb']
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, hp]

end Restriction

section Complete

variable {A C D : SimplicialObject SSet.{u}}

/-- The levelwise homotopy fibre product of two maps `f : A ⟶ C` and `g : D ⟶ C` of complete
Segal spaces is a complete Segal space. An arrow of it is invertible exactly when its two
components are, so its space of invertible arrows is the homotopy fibre product of the spaces of
invertible arrows, to which the homotopy fibre product of the spaces of objects maps by a weak
homotopy equivalence. -/
theorem isCompleteSegalSpace_hoPullbackFunctor (f : A ⟶ C) (g : D ⟶ C)
    (hA : IsCompleteSegalSpace A) (hC : IsCompleteSegalSpace C) (hD : IsCompleteSegalSpace D) :
    IsCompleteSegalSpace (hoPullbackFunctor f g) := by
  have sW := isSegalSpace_hoPullbackFunctor f g hA.1 hC.1 hD.1
  refine (isCompleteSegalSpace_iff_exists _).2 ⟨sW, ?_⟩
  obtain ⟨φA, hφA, wA⟩ := hA.exists_comp_ι
  obtain ⟨φC, hφC, wC⟩ := hC.exists_comp_ι
  obtain ⟨φD, hφD, wD⟩ := hD.exists_comp_ι
  have kA := hA.1.1
  have kC := hC.1.1
  have kD := hD.1.1
  have := kA 0
  have := kC 0
  have := kD 0
  have := kanComplex_invSpace kA
  have := kanComplex_invSpace kC
  have := kanComplex_invSpace kD
  -- the maps between the spaces of invertible arrows
  have hfA : SSet.Subcomplex.range ((invSpace A).ι ≫ f.app (op ⦋1⦌)) ≤ invSpace C :=
    range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map f
  have hgD : SSet.Subcomplex.range ((invSpace D).ι ≫ g.app (op ⦋1⦌)) ≤ invSpace C :=
    range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map g
  have hf' : SSet.Subcomplex.lift _ hfA ≫ (invSpace C).ι = (invSpace A).ι ≫ f.app (op ⦋1⦌) :=
    SSet.Subcomplex.lift_ι _ _
  have hg' : SSet.Subcomplex.lift _ hgD ≫ (invSpace C).ι = (invSpace D).ι ≫ g.app (op ⦋1⦌) :=
    SSet.Subcomplex.lift_ι _ _
  generalize SSet.Subcomplex.lift _ hfA = f' at hf'
  generalize SSet.Subcomplex.lift _ hgD = g' at hg'
  -- the comparison of the homotopy fibre products
  have hθf : f.app (op ⦋0⦌) ≫ φC = φA ≫ f' := by
    rw [← cancel_mono (invSpace C).ι, Category.assoc, Category.assoc, hφC, hf',
      reassoc_of% hφA]
    exact (f.naturality (SimplexCategory.σ 0).op).symm
  have hθg : g.app (op ⦋0⦌) ≫ φC = φD ≫ g' := by
    rw [← cancel_mono (invSpace C).ι, Category.assoc, Category.assoc, hφC, hg',
      reassoc_of% hφD]
    exact (g.naturality (SimplexCategory.σ 0).op).symm
  have wθ : IsWeakEquivalence (hoPullback.map φA φD φC hθf hθg) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence wA wD wC hθf hθg
  have hθj : hoPullback.map φA φD φC hθf hθg ≫
      hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf' hg' =
        SimplicialObject.σ (hoPullbackFunctor f g) 0 :=
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ hφA hφD hφC)
  generalize hoPullback.map φA φD φC hθf hθg = θ at wθ hθj
  -- the projections are maps of simplicial spaces
  let π₁ : hoPullbackFunctor f g ⟶ A :=
    { app := fun j => hoPullback.fst (f.app j) (g.app j)
      naturality := fun _ _ φ =>
        hoPullback.map_fst _ _ _ (f.naturality φ).symm (g.naturality φ).symm }
  let π₂ : hoPullbackFunctor f g ⟶ D :=
    { app := fun j => hoPullback.snd (f.app j) (g.app j)
      naturality := fun _ _ φ =>
        hoPullback.map_snd _ _ _ (f.naturality φ).symm (g.naturality φ).symm }
  -- the space of invertible arrows, as a simplicial subset of the homotopy fibre product
  obtain ⟨SW, hSW⟩ : ∃ SW : (hoPullback (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))).Subcomplex,
      SW = invSpace (hoPullbackFunctor f g) := ⟨_, rfl⟩
  have hSW₀ : ∀ t : (SW : SSet.{u}) _⦋0⦌, IsInvertible (hoPullbackFunctor f g) t.1 := by
    subst hSW
    exact fun t => isInvertible_of_mem_invSpace t.2
  -- an arrow with invertible components is invertible
  have hj : SSet.Subcomplex.range
      (hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf' hg') ≤ SW := by
    subst hSW
    refine range_le_invSpace (X := hoPullbackFunctor f g)
      (hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf' hg') fun q => ?_
    obtain ⟨c, hc⟩ := wθ.bijective_mapπ₀.2 (SSet.π₀.mk q)
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have h₁ := congrArg (SSet.mapπ₀
      (hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf' hg')) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
    refine (isInvertible_congr_of_π₀_mk_eq sW.1 h₁).1 ?_
    have h₂ := congrArg (fun ψ => ψ.app (op ⦋0⦌) w) hθj
    simp only [NatTrans.comp_app] at h₂
    exact (congrArg (IsInvertible (hoPullbackFunctor f g)) h₂).mpr
      (isInvertible_degenerate (hoPullbackFunctor f g) w)
  -- the components of an invertible arrow are invertible
  have ha : SSet.Subcomplex.range (SW.ι ≫ hoPullback.fst (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))) ≤
      invSpace A :=
    range_le_invSpace (X := A) _ fun t => (hSW₀ t).map π₁
  have hb : SSet.Subcomplex.range (SW.ι ≫ hoPullback.snd (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))) ≤
      invSpace D :=
    range_le_invSpace (X := D) _ fun t => (hSW₀ t).map π₂
  -- the path of an invertible arrow is a path of invertible arrows
  obtain ⟨p, hp⟩ := exists_comp_map_invSpace_ι_eq (X := C)
    (SW.ι ≫ hoPullback.path (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))) (by
      intro i k
      have e₀ := congrArg (fun ψ => ψ.app (op ⦋0⦌) k.1)
        (hoPullback.condition₀ (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)))
      have e₁ := congrArg (fun ψ => ψ.app (op ⦋0⦌) k.1)
        (hoPullback.condition₁ (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)))
      fin_cases i
      · exact (congrArg (IsInvertible C) e₀).mp (((hSW₀ k).map π₁).map f)
      · exact (congrArg (IsInvertible C) e₁).mp (((hSW₀ k).map π₂).map g))
  have hiso := isIso_subcomplex_lift_hoPullback_map SW hf' hg' hj ha hb p hp
  subst hSW
  exact ⟨θ ≫ SSet.Subcomplex.lift _ hj, (Category.assoc _ _ _).trans hθj,
    wθ.comp (@isWeakEquivalence_of_isIso _ _ _ hiso)⟩

/-- A simplicial space isomorphic to a complete Segal space is a complete Segal space. -/
theorem IsCompleteSegalSpace.of_iso {X Y : SimplicialObject SSet.{u}} (e : X ≅ Y)
    (h : IsCompleteSegalSpace X) : IsCompleteSegalSpace Y := by
  obtain ⟨φ, hφ, wφ⟩ := h.exists_comp_ι
  have hr : SSet.Subcomplex.range ((invSpace X).ι ≫ e.hom.app (op ⦋1⦌)) ≤ invSpace Y :=
    range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map e.hom
  have hr' : SSet.Subcomplex.range ((invSpace Y).ι ≫ e.inv.app (op ⦋1⦌)) ≤ invSpace X :=
    range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map e.inv
  have hiso : IsIso (SSet.Subcomplex.lift _ hr) := by
    refine ⟨SSet.Subcomplex.lift _ hr', ?_, ?_⟩
    · rw [← cancel_mono (invSpace X).ι, Category.assoc, SSet.Subcomplex.lift_ι,
        SSet.Subcomplex.lift_ι_assoc, Category.assoc, ← NatTrans.comp_app, e.hom_inv_id,
        NatTrans.id_app, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (invSpace Y).ι, Category.assoc, SSet.Subcomplex.lift_ι,
        SSet.Subcomplex.lift_ι_assoc, Category.assoc, ← NatTrans.comp_app, e.inv_hom_id,
        NatTrans.id_app, Category.comp_id, Category.id_comp]
  refine (isCompleteSegalSpace_iff_exists _).2
    ⟨h.1.of_iso e, e.inv.app (op ⦋0⦌) ≫ φ ≫ SSet.Subcomplex.lift _ hr, ?_,
      (isWeakEquivalence_of_isIso _).comp (wφ.comp (isWeakEquivalence_of_isIso _))⟩
  have hσ : X.σ 0 ≫ e.hom.app (op ⦋1⦌) = e.hom.app (op ⦋0⦌) ≫ Y.σ 0 :=
    e.hom.naturality (SimplexCategory.σ 0).op
  rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, reassoc_of% hφ, hσ,
    ← Category.assoc, ← NatTrans.comp_app, e.inv_hom_id, NatTrans.id_app, Category.id_comp]

/-- The levelwise product of two complete Segal spaces is a complete Segal space. -/
theorem isCompleteSegalSpace_tensor {A B : SimplicialObject SSet.{u}}
    (hA : IsCompleteSegalSpace A) (hB : IsCompleteSegalSpace B) :
    IsCompleteSegalSpace (A ⊗ B) :=
  (isCompleteSegalSpace_hoPullbackFunctor (toPoint A) (toPoint B) hA
    ((isCompleteSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero) hB).of_iso
    (hoPullbackFunctorToPointIso A B)

end Complete

section NUple

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The completeness condition at a place passes to isomorphic n-uple simplicial spaces. -/
theorem SatisfiesCSS.of_iso {X Y : NUpleSimplicialSpace.{u} n} {i : Fin n} (e : X ≅ Y)
    (h : SatisfiesCSS X i) : SatisfiesCSS Y i :=
  fun k => (h k).of_iso (Functor.isoWhiskerLeft (sliceFunctor i (zeroAfter i k)).op e)

/-- An n-uple simplicial space isomorphic to a complete n-fold Segal space is a complete n-fold
Segal space. -/
theorem IsCompleteNFoldSegal.of_iso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal Y :=
  ⟨h.1.of_iso e, fun k => have := h.2.1 k; kanComplex_of_isIso (e.inv.app (op k)),
    fun i => (h.2.2 i).of_iso e⟩

/-- The constant n-uple simplicial space on the point satisfies the completeness condition at
every place. -/
theorem satisfiesCSS_const_point (i : Fin n) :
    SatisfiesCSS ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})) i :=
  fun _ => (isCompleteSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero

/-- A levelwise homotopy fibre product of n-uple simplicial spaces that satisfy the completeness
condition at the place `i` satisfies it. -/
theorem SatisfiesCSS.hoPullbackFunctor {F G H : NUpleSimplicialSpace.{u} n} {i : Fin n}
    (f : F ⟶ H) (g : G ⟶ H) (hF : SatisfiesCSS F i) (hH : SatisfiesCSS H i)
    (hG : SatisfiesCSS G i) : SatisfiesCSS (hoPullbackFunctor f g) i :=
  fun k => isCompleteSegalSpace_hoPullbackFunctor
    (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op f)
    (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op g) (hF k) (hH k) (hG k)

/-- A levelwise product of n-uple simplicial spaces that satisfy the completeness condition at
the place `i` satisfies it. -/
theorem SatisfiesCSS.tensor {A B : NUpleSimplicialSpace.{u} n} {i : Fin n}
    (hA : SatisfiesCSS A i) (hB : SatisfiesCSS B i) : SatisfiesCSS (A ⊗ B) i :=
  (SatisfiesCSS.hoPullbackFunctor (toPoint A) (toPoint B) hA (satisfiesCSS_const_point i)
    hB).of_iso (hoPullbackFunctorToPointIso A B)

end NUple

end HigherCat
