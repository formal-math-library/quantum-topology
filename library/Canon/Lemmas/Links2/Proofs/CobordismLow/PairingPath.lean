/-
Paths of pairings in symmetric monoidal Segal spaces.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Realize
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.Links2.Proofs.CobordismLow.PairingMap

/-!
# Paths of pairings in symmetric monoidal Segal spaces

A path of pairings joins the pairs of objects, the points of the unit and the arrows of its ends. So
it gives isomorphisms in the homotopy category that take the arrow of the first pairing to the arrow
of the second one. Whether a pairing is nondegenerate therefore only depends on its path component.

## Main results

* `Published2.Links.CobordismLow.exists_iso_pairingClass_of_path`
* `Published2.Links.CobordismLow.isNondegenerate_iff_of_π₀_eq`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow CobordismLow.DimensionOne Published2.NondegeneratePairing

namespace Published2.Links.CobordismLow

section Fibre

universe u

variable {X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z] {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A path in a homotopy pullback from `v` to `w` carries the component of `v` in the homotopy fibre
to that of `w`, along the path of their images in the base. -/
theorem pathEquiv_toFibre (e : Δ[1] ⟶ hoPullback f g) {v w : (hoPullback f g) _⦋0⦌}
    (hv : intervalVertex 0 ≫ e = SSet.const v) (hw : intervalVertex 1 ≫ e = SSet.const w)
    {γ : Δ[1] ⟶ Z} (hγ : e ≫ hoPullback.snd f g ≫ g = γ) {z z' : Δ[0] ⟶ Z}
    (h₀ : z ≫ 𝟙 Z = intervalVertex 0 ≫ γ) (h₁ : z' ≫ 𝟙 Z = intervalVertex 1 ≫ γ)
    (k₀ : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) v) = z)
    (k₁ : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) w) = z') :
    hoPullback.pathEquiv f γ h₀ h₁ (SSet.π₀.mk (hoPullback.toFibre v k₀)) =
      SSet.π₀.mk (hoPullback.toFibre w k₁) := by
  let E : Δ[1] ⟶ hoPullback f γ := hoPullback.mk (e ≫ hoPullback.fst f g) (𝟙 Δ[1])
    (e ≫ hoPullback.path f g) (by simp [hoPullback.condition₀])
    (by simp [← hγ, hoPullback.condition₁])
  have key : ∀ (i : Fin 2) {v : (hoPullback f g) _⦋0⦌} (hv : intervalVertex i ≫ e = SSet.const v)
      {z : Δ[0] ⟶ Z} (h : z ≫ 𝟙 Z = intervalVertex i ≫ γ)
      (k : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) v) = z),
      (hoPullback.map (f := f) (g := z) (f' := f) (g' := γ) (𝟙 X) (intervalVertex i) (𝟙 Z)
        (by simp) h).app _ (hoPullback.toFibre v k) = SSet.yonedaEquiv (intervalVertex i ≫ E) := by
    intro i v hv z h k
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (hoPullback.hom_ext ?_ ?_ ?_))
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, Category.assoc,
        hoPullback.mk_fst, Category.comp_id, reassoc_of% hv, SSet.const_comp]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, Category.assoc,
        hoPullback.mk_snd, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, Category.assoc,
        hoPullback.mk_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id, reassoc_of% hv,
        SSet.const_comp]
  rw [hoPullback.pathEquiv_eq_iff, SSet.mapπ₀_mk, SSet.mapπ₀_mk, key 0 hv, key 1 hw,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
    ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ (Subsingleton.elim _ _)

/-- A map into a product followed by a product of maps is the pair of the composites. -/
theorem comp_tensorHom_eq_lift {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {V W P Q P' Q' R S : C} (e : V ⟶ W) (s : W ⟶ P ⊗ Q) {t : P ⟶ P'} {t' : Q ⟶ Q'} {z : P' ⟶ R}
    {z' : Q' ⟶ S} {a : P ⟶ R} {b : Q ⟶ S} (h : t ≫ z = a) (h' : t' ≫ z' = b) :
    e ≫ s ≫ (a ⊗ₘ b) = lift ((e ≫ s ≫ fst _ _ ≫ t) ≫ z) ((e ≫ s ≫ snd _ _ ≫ t') ≫ z') := by
  subst h h'
  ext <;> simp

end Fibre

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A path of pairings gives isomorphisms of the pairs of objects and of the units that take the
arrow of its start to that of its end. -/
theorem exists_iso_pairingClass_of_path [hK : ∀ m K, SSet.KanComplex ((A.obj m).obj K)]
    (hA : IsSymmetricMonoidal A) {v w : (pairingSpace A) _⦋0⦌} (e : Δ[1] ⟶ pairingSpace A)
    (h₀ : intervalVertex 0 ≫ e = SSet.const v) (h₁ : intervalVertex 1 ≫ e = SSet.const w) :
    ∃ (Φ : hoCat.mk (pairOf v) ≅ hoCat.mk (pairOf w))
      (ζ : hoCat.mk (pointOf v) ≅ hoCat.mk (pointOf w)),
      (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).map Φ.hom ≫ pairingClass w =
        pairingClass v ≫ (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).map ζ.hom := by
  have : ∀ (m : SegalGamma) (k : SimplexCategoryᵒᵖ),
      SSet.KanComplex ((A.obj m).zeroSlice.obj k) := fun m k => hK _ _
  have hK' : ∀ (m : SegalGamma) (k l : SimplexCategoryᵒᵖ),
      SSet.KanComplex ((A.obj m).zeroSlice.obj k ⊗ (A.obj m).zeroSlice.obj l) :=
    fun m k l => kanComplex_tensor _ _
  have : ∀ (m : SegalGamma) (k l r : SimplexCategoryᵒᵖ), SSet.KanComplex
      ((A.obj m).zeroSlice.obj k ⊗ ((A.obj m).zeroSlice.obj l ⊗ (A.obj m).zeroSlice.obj r)) :=
    fun m k l r => kanComplex_tensor _ _
  have hS : ∀ m, IsSegalSpace (A.obj m).zeroSlice := fun m => (hA.1 m).isSegalSpace_zeroSlice
  have hend : ∀ {i : Fin 2} {v : (pairingSpace A) _⦋0⦌} (h : intervalVertex i ≫ e = SSet.const v)
      {K : SSet.{0}} (k : pairingSpace A ⟶ K),
      intervalVertex i ≫ e ≫ k = SSet.const (k.app (op ⦋0⦌) v) := fun h _ k =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) h).trans (SSet.const_comp _ _))
  let toSlice := fun m : SegalGamma =>
    (A.obj m).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  let T : pairingSpace A ⟶ (A.obj (2 : ℕ)).zeroSlice _⦋0⦌ :=
    hoPullback.snd _ _ ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ toSlice _
  let U : pairingSpace A ⟶ (A.obj (0 : ℕ)).zeroSlice _⦋0⦌ :=
    hoPullback.snd _ _ ≫ SemiCartesianMonoidalCategory.snd _ _ ≫ toSlice _
  obtain ⟨T', k₀, k₁, hT, hT'⟩ :=
    exists_pathHom_inv (hS _) (x := pairOf v) (y := pairOf w) (e ≫ T) (hend h₀ T) (hend h₁ T)
  obtain ⟨U', l₀, l₁, hU, hU'⟩ :=
    exists_pathHom_inv (hS _) (x := pointOf v) (y := pointOf w) (e ≫ U) (hend h₀ U) (hend h₁ U)
  refine ⟨⟨pathHom (x := pairOf v) (y := pairOf w) (e ≫ T) (hend h₀ T) (hend h₁ T),
      pathHom T' k₀ k₁, hT, hT'⟩,
    ⟨pathHom (x := pointOf v) (y := pointOf w) (e ≫ U) (hend h₀ U) (hend h₁ U),
      pathHom U' l₀ l₁, hU, hU'⟩, ?_⟩
  let fold := A.map (SegalGamma.ofFun (m' := 1) ![1, 1])
  let unit := A.map (SegalGamma.unitHom (1 : ℕ))
  have vert : ∀ {m : ℕ} (f : A.obj m ⟶ A.obj (1 : ℕ)) {r : Δ[1] ⟶ (A.obj m).zeroSlice _⦋0⦌}
      {i : Fin 2} {x : (A.obj m).Obj}, intervalVertex i ≫ r = SSet.const ((A.obj m).objZero x) →
      intervalVertex i ≫ r ≫ (Bridge.zeroSliceMap f).app (op ⦋0⦌) =
        SSet.const ((A.obj (1 : ℕ)).objZero (objMap f x)) := fun f _ _ x h => by
    rw [← Category.assoc, h, SSet.const_comp]
    exact congrArg SSet.const
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) (op ⦋0⦌)) x)
  refine (congrArg (· ≫ pairingClass w) (map_pathHom fold (e ≫ T) (hend h₀ T) (hend h₁ T)
    (vert fold (hend h₀ T)) (vert fold (hend h₁ T)))).trans (Eq.trans ?_
      (congrArg (pairingClass v ≫ ·) (map_pathHom unit (e ≫ U) (hend h₀ U) (hend h₁ U)
        (vert unit (hend h₀ U)) (vert unit (hend h₁ U)))).symm)
  have key := pathHom_comp_classHom (X := A.obj (1 : ℕ)) (hS _)
    ((e ≫ T) ≫ (Bridge.zeroSliceMap fold).app (op ⦋0⦌))
    ((e ≫ U) ≫ (Bridge.zeroSliceMap unit).app (op ⦋0⦌))
    (vert fold (hend h₀ T)) (vert fold (hend h₁ T)) (vert unit (hend h₀ U)) (vert unit (hend h₁ U))
    (SSet.π₀.mk (hoPullback.toFibre v rfl))
  refine Eq.trans (congrArg (fun c => pathHom _ _ _ ≫ classHom (X := A.obj (1 : ℕ))
    (x := objMap fold (pairOf w)) (y := objMap unit (pointOf w)) c)
    (a₁ := SSet.π₀.mk (hoPullback.toFibre w rfl)) ?_) key
  refine (@pathEquiv_toFibre _ _ _ (hK _ _) (hK' (1 : ℕ) _ _) _ _ e v w h₀ h₁ _ ?_ _ _ _ _ _
    rfl).symm
  exact comp_tensorHom_eq_lift e _
    (fold.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
    (unit.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

variable [hK : ∀ m K, SSet.KanComplex ((A.obj m).obj K)]
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (c : InducedComparisons A) {v w : (pairingSpace A) _⦋0⦌}

/-- Whether a pairing is nondegenerate is constant along edges of the space of pairings. -/
theorem isNondegenerate_iff_of_edge (e : SSet.Edge v w) :
    IsNondegenerate c v ↔ IsNondegenerate c w := by
  obtain ⟨Φ, ζ, h⟩ := exists_iso_pairingClass_of_path c.isSymmetricMonoidal
    (SSet.yonedaEquiv.symm e.edge) (intervalVertex_zero_comp_edge e)
    (intervalVertex_one_comp_edge e)
  let u := (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).mapIso ζ
  rw [isNondegenerate_iff, isNondegenerate_iff]
  refine and_congr ?_ ⟨fun hv => hv.of_iso Φ.symm u ?_, fun hw => hw.of_iso Φ u.symm ?_⟩
  · rw [← nonempty_hasRightDual_iff_hasLeftDual, ← nonempty_hasRightDual_iff_hasLeftDual]
    exact nonempty_hasRightDual_congr
      ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).mapIso Φ)
  · rw [← cancel_epi ((hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).map Φ.hom), h,
      ← Functor.map_comp_assoc]
    simp [u]
  · rw [← Category.assoc, h, Category.assoc]
    simp [u, ← Functor.map_comp]

/-- Whether a pairing is nondegenerate only depends on its path component. -/
theorem isNondegenerate_iff_of_π₀_eq (h : SSet.π₀.mk v = SSet.π₀.mk w) :
    IsNondegenerate c v ↔ IsNondegenerate c w := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ e => exact isNondegenerate_iff_of_edge c e.some
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Published2.Links.CobordismLow
