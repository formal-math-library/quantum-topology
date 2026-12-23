import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainReading
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.TriangleDuals

/-!
# Adjoints along one direction give duals

In a simplicial object of Segal spaces an adjoint pair of points over the interval is sent, by a
functor with associative and unital comparisons of the product, to a pair of dual objects.

## Main results

* `HigherFusion.nonempty_exactPairing_of_isAdjointPair`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (zeroSliceFunctor hoArrow exists_hoArrow_eq hoArrow_id hoArrow_map
  hoArrow_injective hoArrow_eqToHom_comp isComposite_hoArrow_iff isIso_hoArrow_iff eq_hoArrow_comp
  isComposite_congr zeroSliceFunctor_map_objZero bijective_objZero)

noncomputable section

namespace HigherFusion

variable {X : SimplicialObject (NUpleSimplicialSpace.{0} (0 + 1))}
  (hX : ∀ a, IsSegalSpace (X.obj a).zeroSlice) {n k m : SimplexCategory}
  {W : hoCat (X.obj (op n))} {θ θ' : k ⟶ n}

/-- The point of a face is the face of the point. -/
theorem map_objZero_chainOperator (θ : k ⟶ n) (W : hoCat (X.obj (op n))) :
    (((X ⋙ zeroSliceFunctor).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((X.obj (op n)).objZero W.as) =
      (X.obj (op k)).objZero ((chainOperator X θ).obj W).as :=
  zeroSliceFunctor_map_objZero (X.map θ.op) W.as

/-- The arrow of an image on a face is the image of the arrow. -/
theorem hoArrow_faceImage (g : m ⟶ k) {c c' : m ⟶ n} (hc : g ≫ θ = c) (hc' : g ≫ θ' = c')
    (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :
    (hoArrow (hX (op k)) f).map ((X ⋙ zeroSliceFunctor).map g.op) =
      hoArrow (hX (op m)) (faceImage g hc hc' f) :=
  (hoArrow_map (hX (op k)) (hX (op m)) (X.map g.op) f).symm.trans
    (hoArrow_eqToHom_comp _ _ _ _).symm

/-- The image on a face along equal operators. -/
theorem faceImage_congr {g g' : m ⟶ k} (hg : g = g') {c c' : m ⟶ n} (hc : g ≫ θ = c)
    (hc' : g ≫ θ' = c') (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :
    faceImage g hc hc' f = faceImage g' (hg ▸ hc) (hg ▸ hc') f := by
  subst hg
  rfl

variable {M : Type} [SmallCategory M] [MonoidalCategory M] {G : hoCat (X _⦋1⦌) ⥤ M}
  (τ : ProductAlong G) (ε : UnitAlong G) (hA : τ.IsAssociator) (hL : τ.IsLeftUnitor ε)
  (hR : τ.IsRightUnitor ε)

include hX hA hL hR in
/-- **Adjoint points over the interval are sent to dual objects.** -/
theorem nonempty_exactPairing_of_isAdjointPair (l r : (X _⦋1⦌).Obj)
    (h : AdmitsAdjoints.IsAdjointPair (X ⋙ zeroSliceFunctor) ((X _⦋1⦌).objZero l)
      ((X _⦋1⦌).objZero r)) :
    Nonempty (ExactPairing (G.obj (hoCat.mk l)) (G.obj (hoCat.mk r))) := by
  obtain ⟨ω, hω, hel, her⟩ := h
  obtain ⟨w, rfl⟩ := (bijective_objZero (X _⦋4⦌)).2 ω
  let W : hoCat (X _⦋4⦌) := hoCat.mk w
  let tr (a b c : Fin 5) : (⦋2⦌ : SimplexCategory) ⟶ ⦋4⦌ :=
    SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left
  let ed (a b : Fin 5) : (⦋1⦌ : SimplexCategory) ⟶ ⦋4⦌ :=
    SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left
  have htr : ∀ a b c, triangleOf (X ⋙ zeroSliceFunctor) ((X _⦋4⦌).objZero w) a b c =
      (X _⦋2⦌).objZero ((chainOperator X (tr a b c)).obj W).as := fun a b c =>
    map_objZero_chainOperator (tr a b c) W
  have hed : ∀ a b, edgeOf (X ⋙ zeroSliceFunctor) ((X _⦋4⦌).objZero w) a b =
      (X _⦋1⦌).objZero ((chainOperator X (ed a b)).obj W).as := fun a b =>
    map_objZero_chainOperator (ed a b) W
  have idEdge : ∀ a b, HoArrow.id (edgeOf (X ⋙ zeroSliceFunctor) ((X _⦋4⦌).objZero w) a b) =
      hoArrow (hX (op ⦋1⦌)) (𝟙 ((chainOperator X (ed a b)).obj W)) := fun a b =>
    (congrArg HoArrow.id (hed a b)).trans (hoArrow_id _ _).symm
  obtain ⟨A, B, C, D, T, T', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA', hB',
    hC', hD', hu, hc, ⟨z, hz, hl⟩, ⟨z', hz', hr⟩⟩ := (unitCounitCell_iff_adjunctionArrows _).1 hω
  obtain ⟨a, rfl⟩ := exists_hoArrow_eq (hX (op ⦋2⦌)) A (hAs.trans (htr 3 3 4))
    (hAt.trans (htr 1 3 4))
  obtain ⟨b, rfl⟩ := exists_hoArrow_eq (hX (op ⦋2⦌)) B (hBs.trans (htr 1 2 4))
    (hBt.trans (htr 1 2 2))
  obtain ⟨c, rfl⟩ := exists_hoArrow_eq (hX (op ⦋2⦌)) C (hCs.trans (htr 0 1 1))
    (hCt.trans (htr 0 1 3))
  obtain ⟨d, rfl⟩ := exists_hoArrow_eq (hX (op ⦋2⦌)) D (hDs.trans (htr 0 2 3))
    (hDt.trans (htr 2 2 3))
  obtain ⟨t, rfl⟩ := exists_hoArrow_eq (hX (op ⦋2⦌)) T (hTs.trans (htr 0 1 2))
    (hTt.trans (htr 2 3 4))
  obtain ⟨t', rfl⟩ := exists_hoArrow_eq (hX (op ⦋2⦌)) T'
    (p := (chainOperator X (tr 2 3 4)).obj W) (q := (chainOperator X (tr 0 1 2)).obj W)
    hT'.endpoints.2.1.symm hT.endpoints.2.2.symm
  let T₀ : (chainOperator X (tr 0 1 2)).obj W ≅ (chainOperator X (tr 2 3 4)).obj W :=
    ⟨t, t', (isComposite_hoArrow_iff (hX (op ⦋2⦌)) t t' (𝟙 _)).1 ((hoArrow_id _ _).symm ▸ hT),
      (isComposite_hoArrow_iff (hX (op ⦋2⦌)) t' t (𝟙 _)).1 ((hoArrow_id _ _).symm ▸ hT')⟩
  have face : ∀ {g : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌} {θ θ' : (⦋2⦌ : SimplexCategory) ⟶ ⦋4⦌}
      {e e' : (⦋1⦌ : SimplexCategory) ⟶ ⦋4⦌} (he : g ≫ θ = e) (he' : g ≫ θ' = e')
      (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W),
      (hoArrow (hX (op ⦋2⦌)) f).map ((X ⋙ zeroSliceFunctor).map g.op) =
        hoArrow (hX (op ⦋1⦌)) (faceImage g he he' f) := fun he he' f =>
    hoArrow_faceImage hX _ he he' f
  have δ₀ : ∀ {i j k : Fin 5} (h : i ≤ j) (h' : j ≤ k),
      SimplexCategory.δ (0 : Fin 3) ≫ tripleOp h h' = intervalOp h' :=
    fun h h' => (δ_zero_tripleOp h h')
  have δ₁ : ∀ {i j k : Fin 5} (h : i ≤ j) (h' : j ≤ k),
      SimplexCategory.δ (1 : Fin 3) ≫ tripleOp h h' = intervalOp (h.trans h') :=
    fun h h' => (δ_one_tripleOp h h')
  have δ₂ : ∀ {i j k : Fin 5} (h : i ≤ j) (h' : j ≤ k),
      SimplexCategory.δ (2 : Fin 3) ≫ tripleOp h h' = intervalOp h :=
    fun h h' => (δ_two_tripleOp h h')
  -- the six faces that are identities or composites
  have fA : faceImage (SimplexCategory.δ (0 : Fin 3)) (c := ed 3 4) (c' := ed 3 4)
      (δ₀ _ _) (δ₀ _ _) a = 𝟙 _ :=
    hoArrow_injective (hX (op ⦋1⦌)) ((face _ _ a).symm.trans (hA'.trans (idEdge 3 4)))
  have fB : faceImage (SimplexCategory.δ (2 : Fin 3)) (c := ed 1 2) (c' := ed 1 2)
      (δ₂ _ _) (δ₂ _ _) b = 𝟙 _ :=
    hoArrow_injective (hX (op ⦋1⦌)) ((face _ _ b).symm.trans (hB'.trans (idEdge 1 2)))
  have fC : faceImage (SimplexCategory.δ (2 : Fin 3)) (c := ed 0 1) (c' := ed 0 1)
      (δ₂ _ _) (δ₂ _ _) c = 𝟙 _ :=
    hoArrow_injective (hX (op ⦋1⦌)) ((face _ _ c).symm.trans (hC'.trans (idEdge 0 1)))
  have fD : faceImage (SimplexCategory.δ (0 : Fin 3)) (c := ed 2 3) (c' := ed 2 3)
      (δ₀ _ _) (δ₀ _ _) d = 𝟙 _ :=
    hoArrow_injective (hX (op ⦋1⦌)) ((face _ _ d).symm.trans (hD'.trans (idEdge 2 3)))
  let s : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
    (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) ≫
      SimplexCategory.δ (0 : Fin 3)
  have hs : s = intervalOp (le_refl (1 : Fin 3)) := by decide
  have hmap : (((hoArrow (hX (op ⦋2⦌)) t').map (SimplicialObject.δ (X ⋙ zeroSliceFunctor) 0)).map
        (SimplicialObject.δ (X ⋙ zeroSliceFunctor) 1)).map
          (SimplicialObject.σ (X ⋙ zeroSliceFunctor) 0) =
      hoArrow (hX (op ⦋1⦌)) (faceImage s (c := ed 3 3) (c' := ed 1 1)
        (hs ▸ intervalOp_comp _ (tr 2 3 4)) (hs ▸ intervalOp_comp _ (tr 0 1 2)) t') := by
    rw [HoArrow.map_map, HoArrow.map_map]
    refine (congrArg (fun φ => HoArrow.map φ _) ?_).trans (face (g := s) _ _ t')
    change (X ⋙ zeroSliceFunctor).map _ ≫ (X ⋙ zeroSliceFunctor).map _ ≫
      (X ⋙ zeroSliceFunctor).map _ = _
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  have eu := (isComposite_hoArrow_iff (hX (op ⦋1⦌)) _ _ _).1
    ((isComposite_congr hmap (face (δ₀ _ _) (δ₀ _ _) c) (face (δ₂ _ _) (δ₂ _ _) a)).1 hu)
  have ec := (isComposite_hoArrow_iff (hX (op ⦋1⦌)) _ _ _).1
    ((isComposite_congr (face (δ₁ _ _) (δ₁ _ _) t') (face (δ₂ _ _) (δ₂ _ _) d)
      (face (δ₀ _ _) (δ₀ _ _) b)).1 hc)
  have el := (isComposite_hoArrow_iff (hX (op ⦋1⦌)) _ _ _).1
    ((isComposite_congr (face (δ₀ _ _) (δ₀ _ _) t) (eq_hoArrow_comp _
      ((isComposite_congr (face (δ₁ _ _) (δ₁ _ _) a) (face (δ₁ _ _) (δ₁ _ _) b) rfl).1 hz))
        (idEdge 1 2)).1 hl)
  have er := (isComposite_hoArrow_iff (hX (op ⦋1⦌)) _ _ _).1
    ((isComposite_congr (eq_hoArrow_comp _
      ((isComposite_congr (face (δ₁ _ _) (δ₁ _ _) c) (face (δ₁ _ _) (δ₁ _ _) d) rfl).1 hz'))
      (face (δ₂ _ _) (δ₂ _ _) t') (idEdge 0 1)).1 hr)
  let R {θ θ' : (⦋2⦌ : SimplexCategory) ⟶ ⦋4⦌}
    (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :=
    readChainMap τ ε hA hL hR f
  have hid : ∀ {e : hoCat (X _⦋1⦌)} {f : e ⟶ e}, f = 𝟙 e → G.map f = 𝟙 (G.obj e) := fun h =>
    (congrArg (fun g => G.map g) h).trans (G.map_id _)
  have key : Nonempty (ExactPairing (G.obj ((chainOperator X (ed 1 2)).obj W))
      (G.obj ((chainOperator X (ed 2 3)).obj W))) := by
    refine chainCells.nonempty_exactPairing_of_triangles (readChain τ ε hA hL hR W)
      (R a) (R b) (R c) (R d) (readChainIso τ ε hA hL hR T₀)
      ((congrArg (fun g => G.map g) (faceImage_congr (by decide) _ _ a)).trans (hid fA))
      ((congrArg (fun g => G.map g) (faceImage_congr (by decide) _ _ b)).trans (hid fB))
      ((congrArg (fun g => G.map g) (faceImage_congr (by decide) _ _ c)).trans (hid fC))
      ((congrArg (fun g => G.map g) (faceImage_congr (by decide) _ _ d)).trans (hid fD))
      ?_ ?_ ?_ ?_
    · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((G.map_comp _ _).symm.trans
        (congrArg (fun g => G.map g) ?_))
      refine (congrArg₂ (· ≫ ·) (faceImage_congr hs.symm _ _ t')
        (faceImage_congr (g' := SimplexCategory.δ (0 : Fin 3)) (by decide) _ _ c)).trans
          (eu.trans (faceImage_congr (by decide) _ _ a))
    · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((G.map_comp _ _).symm.trans
        (congrArg (fun g => G.map g) ?_))
      refine (congrArg₂ (· ≫ ·)
        (faceImage_congr (g' := SimplexCategory.δ (1 : Fin 3)) (by decide) _ _ t')
        (faceImage_congr (g' := SimplexCategory.δ (2 : Fin 3)) (by decide) _ _ d)).trans
          (ec.trans (faceImage_congr (by decide) _ _ b))
    · refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans (congrArg (_ ≫ ·)
        (Category.id_comp _)))).trans (Eq.trans ((congrArg (_ ≫ ·) (G.map_comp _ _).symm).trans
          (G.map_comp _ _).symm) (hid ?_))
      refine (congrArg₂ (· ≫ ·)
        (faceImage_congr (g' := SimplexCategory.δ (0 : Fin 3)) (by decide) _ _ t)
        (congrArg₂ (· ≫ ·)
          (faceImage_congr (g' := SimplexCategory.δ (1 : Fin 3)) (by decide) _ _ a)
          (faceImage_congr (g' := SimplexCategory.δ (1 : Fin 3)) (by decide) _ _ b))).trans el
    · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((congrArg (· ≫ _)
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (G.map_comp _ _).symm)).trans
          ((G.map_comp _ _).symm.trans (hid ?_)))
      refine (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·)
          (faceImage_congr (g' := SimplexCategory.δ (1 : Fin 3)) (by decide) _ _ c)
          (faceImage_congr (g' := SimplexCategory.δ (1 : Fin 3)) (by decide) _ _ d))
        (faceImage_congr (g' := SimplexCategory.δ (2 : Fin 3)) (by decide) _ _ t')).trans er
  obtain ⟨P⟩ := key
  obtain ⟨e, he, hes, het⟩ := hel
  obtain ⟨e', he', hes', het'⟩ := her
  obtain ⟨f, rfl⟩ := exists_hoArrow_eq (hX (op ⦋1⦌)) (p := hoCat.mk l) e hes
    (het.trans (hed 1 2))
  obtain ⟨f', rfl⟩ := exists_hoArrow_eq (hX (op ⦋1⦌)) (p := hoCat.mk r) e' hes'
    (het'.trans (hed 2 3))
  have := (isIso_hoArrow_iff _ f).1 he
  have := (isIso_hoArrow_iff _ f').1 he'
  exact ⟨exactPairingCongr (G.mapIso (asIso f)) (G.mapIso (asIso f'))⟩

end HigherFusion

end
