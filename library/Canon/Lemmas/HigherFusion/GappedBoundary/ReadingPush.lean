/-
Readings of endomorphisms pushed along maps of fold spaces.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFunctor
import Canon.HigherCat.LoopGamma

/-!
# Readings along maps

A map of fold spaces that carries `y` to `y'` carries chains of endomorphisms of `y` to chains of
endomorphisms of `y'`, so every reading of the endomorphisms of `y'` pulls back to one of those
of `y`, and maps of readings pull back to maps of readings.

* `HigherFusion.EndReading.pull`: the pulled-back reading.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Chains

variable {n : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} {y : Y.Obj} {y' : Y'.Obj}
  (g : Y ⟶ Y') (h : objMap g y = y')

/-- The arrows of the image of a chain are the images of the arrows of the chain. -/
theorem endChainsPush_comp_chainEdge {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    endChainsPush g h a ≫ chainEdge y' f = chainEdge y f ≫ homSpaceMapOfEq g h h := by
  rw [chainEdge, chainEdge, ← Category.assoc, ← endChainsMap_comp_endChainsPush g h f,
    Category.assoc, Category.assoc]
  congr 1
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · ext : 1 <;> simp

end Chains

section Transport

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- Equal comparisons remain equal when transported along equalities. -/
theorem eqToHom_tensor_transport {a b c a' b' c' a₁ b₁ c₁ a₂ b₂ c₂ d₁ d₂ d₃ : B}
    {cell₁ : a ⊗ b ⟶ c} {cell₂ : a' ⊗ b' ⟶ c'} {ea : a = a'} {eb : b = b'} {ec : c' = c}
    (e : cell₁ = (eqToHom ea ⊗ₘ eqToHom eb) ≫ cell₂ ≫ eqToHom ec) (pa : a₁ = a₂) (pa' : a₂ = a)
    (pb : b₁ = b₂) (pb' : b₂ = b) (pc : c = c₁) (pc' : c₁ = c₂) (qa : a₁ = d₁) (qa' : d₁ = a')
    (qb : b₁ = d₂) (qb' : d₂ = b') (qc : c' = d₃) (qc' : d₃ = c₂) :
    (eqToHom pa ⊗ₘ eqToHom pb) ≫ ((eqToHom pa' ⊗ₘ eqToHom pb') ≫ cell₁ ≫ eqToHom pc) ≫
        eqToHom pc' =
      (eqToHom qa ⊗ₘ eqToHom qb) ≫ ((eqToHom qa' ⊗ₘ eqToHom qb') ≫ cell₂ ≫ eqToHom qc) ≫
        eqToHom qc' := by
  subst ea eb ec e pa pa' pb pb' pc pc' qa qb qc'; simp

/-- The associator law transported along equalities. -/
theorem associator_transport {a b c ab bc t a' b' c' ab' bc' t' : B}
    {c₃ : b ⊗ c ⟶ bc} {c₁ : a ⊗ bc ⟶ t} {c₀ : a ⊗ b ⟶ ab} {c₂ : ab ⊗ c ⟶ t}
    (h : (α_ a b c).hom ≫ a ◁ c₃ ≫ c₁ = c₀ ▷ c ≫ c₂) (pa : a' = a) (pb : b' = b) (pc : c' = c)
    (pab : ab = ab') (pbc : bc = bc') (qab : ab' = ab) (qbc : bc' = bc) (pt : t = t') :
    (α_ a' b' c').hom ≫ a' ◁ ((eqToHom pb ⊗ₘ eqToHom pc) ≫ c₃ ≫ eqToHom pbc) ≫
        ((eqToHom pa ⊗ₘ eqToHom qbc) ≫ c₁ ≫ eqToHom pt) =
      ((eqToHom pa ⊗ₘ eqToHom pb) ≫ c₀ ≫ eqToHom pab) ▷ c' ≫
        ((eqToHom qab ⊗ₘ eqToHom pc) ≫ c₂ ≫ eqToHom pt) := by
  subst pa pb pc pab pbc pt; simpa using h

/-- The left unitor law transported along equalities. -/
theorem leftUnitor_transport {a z z₀ z₁ a' z' z'' : B} {U : 𝟙_ B ⟶ z₀} {U' : 𝟙_ B ⟶ z₁}
    {c : z ⊗ a ⟶ a} {p : z₀ = z} {r : z₀ = z₁} (h : (λ_ a).hom = (U ≫ eqToHom p) ▷ a ≫ c)
    (hU : U' = U ≫ eqToHom r) (pa : a' = a) (pz : z₁ = z'') (pz' : z'' = z') (qz : z' = z)
    (qa : a = a') :
    (λ_ a').hom = ((U' ≫ eqToHom pz) ≫ eqToHom pz') ▷ a' ≫
      (eqToHom qz ⊗ₘ eqToHom pa) ≫ c ≫ eqToHom qa := by
  subst hU r pa pz pz' qz; simpa using h

/-- The right unitor law transported along equalities. -/
theorem rightUnitor_transport {a z z₀ z₁ a' z' z'' : B} {U : 𝟙_ B ⟶ z₀} {U' : 𝟙_ B ⟶ z₁}
    {c : a ⊗ z ⟶ a} {p : z₀ = z} {r : z₀ = z₁} (h : (ρ_ a).hom = a ◁ (U ≫ eqToHom p) ≫ c)
    (hU : U' = U ≫ eqToHom r) (pa : a' = a) (pz : z₁ = z'') (pz' : z'' = z') (qz : z' = z)
    (qa : a = a') :
    (ρ_ a').hom = a' ◁ ((U' ≫ eqToHom pz) ≫ eqToHom pz') ≫
      (eqToHom pa ⊗ₘ eqToHom qz) ≫ c ≫ eqToHom qa := by
  subst hU r pa pz pz' qz; simpa using h

end Transport

variable {n : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj} {y' : Y'.Obj}
  (g : Y ⟶ Y') (h : objMap g y = y')
  {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']

/-- The image on homotopy categories of chains. -/
abbrev pushChain (a : SimplexCategory) :
    hoCat (endChainSpace Y y a) ⥤ hoCat (endChainSpace Y' y' a) :=
  hoCat.map (endChainsPush g h a)

/-- The image on homotopy categories of arrows. -/
abbrev pushArrow : hoCat (Y.homSpace y y) ⥤ hoCat (Y'.homSpace y' y') :=
  hoCat.map (homSpaceMapOfEq g h h)

/-- The arrows of the image of a chain, as functors. -/
theorem pushChain_comp_edgeArrow {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    pushChain g h a ⋙ edgeArrow Y' y' f = edgeArrow Y y f ⋙ pushArrow g h := by
  rw [pushChain, pushArrow, edgeArrow, edgeArrow, ← hoCat.map_comp, ← hoCat.map_comp,
    endChainsPush_comp_chainEdge]

/-- The arrows of the image of a chain. -/
theorem edgeArrow_obj_push {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (endChainSpace Y y a)) :
    (edgeArrow Y' y' f).obj ((pushChain g h a).obj T) =
      (pushArrow g h).obj ((edgeArrow Y y f).obj T) :=
  Functor.congr_obj (pushChain_comp_edgeArrow g h f) T

/-- The image of a chain under a structure map. -/
theorem endChainsMap_obj_push {a b : SimplexCategory} (φ : b ⟶ a)
    (T : hoCat (endChainSpace Y y a)) :
    (pushChain g h b).obj ((hoCat.map (endChainsMap y φ)).obj T) =
      (hoCat.map (endChainsMap y' φ)).obj ((pushChain g h a).obj T) := by
  refine Functor.congr_obj (?_ : hoCat.map (endChainsMap y φ) ⋙ pushChain g h b =
    pushChain g h a ⋙ hoCat.map (endChainsMap y' φ)) T
  rw [pushChain, pushChain, ← hoCat.map_comp, ← hoCat.map_comp, endChainsMap_comp_endChainsPush]

variable {g h}

/-- Comparisons of composites at equal chains. -/
theorem EndReading.tensorCell_congr (R : EndReading Y y B)
    {T T' : hoCat (endChainSpace Y y ⦋2⦌)} (e : T = T') :
    (R.tensorCell T).hom =
      (eqToHom (by rw [e]) ⊗ₘ eqToHom (by rw [e])) ≫ (R.tensorCell T').hom ≫
        eqToHom (by rw [e]) := by
  subst e; simp

/-- Comparisons of units at equal chains. -/
theorem EndReading.unitCell_congr (R : EndReading Y y B)
    {T T' : hoCat (endChainSpace Y y ⦋0⦌)} (e : T = T') :
    (R.unitCell T).hom = (R.unitCell T').hom ≫ eqToHom (by rw [e]) := by
  subst e; simp

variable (g h) (R : EndReading Y' y' B)

/-- The comparison of composites of the pulled-back reading. -/
def EndReading.pullTensorApp (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    R.realize.obj ((pushArrow g h).obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T)) ⊗
        R.realize.obj
          ((pushArrow g h).obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T)) ≅
      R.realize.obj
        ((pushArrow g h).obj ((edgeArrow Y y (SimplexCategory.δ (1 : Fin 3))).obj T)) :=
  (eqToIso (congrArg R.realize.obj (edgeArrow_obj_push g h _ T).symm) ⊗ᵢ
      eqToIso (congrArg R.realize.obj (edgeArrow_obj_push g h _ T).symm)) ≪≫
    R.tensorCell ((pushChain g h ⦋2⦌).obj T) ≪≫
      eqToIso (congrArg R.realize.obj (edgeArrow_obj_push g h _ T))

/-- The pulled-back reading, without its laws. -/
def EndReading.pullTensor :
    (edgeFunctor Y y (pushArrow g h ⋙ R.realize) (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y (pushArrow g h ⋙ R.realize) (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y (pushArrow g h ⋙ R.realize) (SimplexCategory.δ (1 : Fin 3)) :=
  NatIso.ofComponents (EndReading.pullTensorApp g h R) fun {T T'} f => by
    have e := fun (i : Fin 3) => Functor.congr_hom
      (congrArg (· ⋙ R.realize) (pushChain_comp_edgeArrow g h (y := y) (SimplexCategory.δ i))) f
    simp only [Functor.comp_map] at e
    change (R.realize.map ((pushArrow g h).map _) ⊗ₘ R.realize.map ((pushArrow g h).map _)) ≫ _ =
      _ ≫ R.realize.map ((pushArrow g h).map _)
    simp only [EndReading.pullTensorApp, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
      eqToIso.hom, Category.assoc]
    have n := R.tensorCell_naturality ((pushChain g h ⦋2⦌).map f)
    rw [e, e, e] at n
    simp only [← tensorHom_comp_tensorHom, Category.assoc] at n
    rw [← cancel_mono (eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h
      (SimplexCategory.δ (1 : Fin 3)) T').symm))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← n]
    simp [tensorHom_comp_tensorHom_assoc]

/-- The comparison of units of the pulled-back reading at a chain. -/
def EndReading.pullUnitApp (T : hoCat (endChainSpace Y y ⦋0⦌)) :
    𝟙_ B ≅ R.realize.obj
      ((pushArrow g h).obj ((edgeArrow Y y (SimplexCategory.σ (0 : Fin 1))).obj T)) :=
  R.unitCell ((pushChain g h ⦋0⦌).obj T) ≪≫
    eqToIso (congrArg R.realize.obj (edgeArrow_obj_push g h _ T))

/-- The comparison of units of the pulled-back reading. -/
def EndReading.pullUnit : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B) ≅
    edgeFunctor Y y (pushArrow g h ⋙ R.realize) (SimplexCategory.σ (0 : Fin 1)) :=
  NatIso.ofComponents (EndReading.pullUnitApp g h R) fun {T T'} f => by
    have n := R.unitIso.hom.naturality ((pushChain g h ⦋0⦌).map f)
    have e := Functor.congr_hom (congrArg (· ⋙ R.realize)
      (pushChain_comp_edgeArrow g h (y := y) (SimplexCategory.σ (0 : Fin 1)))) f
    simp only [Functor.comp_map] at e
    change 𝟙 _ ≫ (R.unitCell _).hom =
      (R.unitCell _).hom ≫ R.realize.map ((edgeArrow Y' y' _).map _) at n
    change 𝟙 _ ≫ _ = _ ≫ R.realize.map ((pushArrow g h).map ((edgeArrow Y y _).map f))
    refine (Category.id_comp _).trans ?_
    replace n := (Category.id_comp _).symm.trans n
    rw [e] at n
    simp [EndReading.pullUnitApp, n]

/-- The comparison at a triangle of the pulled-back reading. -/
theorem EndReading.pull_cellAt {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    (compositeIsoAt Y y (pushArrow g h ⋙ R.realize) (EndReading.pullTensor g h R)
        φ hp hq hr T).hom =
      (eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h p T).symm) ⊗ₘ
          eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h q T).symm)) ≫
        (R.cellAt φ hp hq hr ((pushChain g h a).obj T)).hom ≫
          eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h r T)) := by
  rw [R.cellAt_hom, eqToHom_map, eqToHom_map, eqToHom_map]
  simp only [compositeIsoAt, edgeCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  change _ ≫ (EndReading.pullTensorApp g h R _).hom ≫ _ = _
  simp only [EndReading.pullTensorApp, Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom]
  exact eqToHom_tensor_transport (R.tensorCell_congr (endChainsMap_obj_push g h φ T))
    _ _ _ _ _ _ _ _ _ _ _ _

/-- The reading pulled back along a map. -/
def EndReading.pull : EndReading Y y B where
  realize := pushArrow g h ⋙ R.realize
  tensorIso := EndReading.pullTensor g h R
  unitIso := EndReading.pullUnit g h R
  associator_eq T := by
    simp only [EndReading.pull_cellAt]
    exact associator_transport (R.associator_eq ((pushChain g h ⦋3⦌).obj T))
      _ _ _ _ _ _ _ _
  leftUnitor_eq T := by
    have hu := R.leftUnitor_cell ((pushChain g h ⦋1⦌).obj T)
    rw [eqToHom_map] at hu
    simp only [EndReading.pull_cellAt, edgeCompIso, eqToIso.inv]
    change _ = ((EndReading.pullUnitApp g h R _).hom ≫ _) ▷ _ ≫ _
    simp only [EndReading.pullUnitApp, Iso.trans_hom, eqToIso.hom]
    exact leftUnitor_transport hu
      (R.unitCell_congr (endChainsMap_obj_push g h (SimplexCategory.δ (0 : Fin 2)) T)) _ _ _ _ _
  rightUnitor_eq T := by
    have hu := R.rightUnitor_cell ((pushChain g h ⦋1⦌).obj T)
    rw [eqToHom_map] at hu
    simp only [EndReading.pull_cellAt, edgeCompIso, eqToIso.inv]
    change _ = _ ◁ ((EndReading.pullUnitApp g h R _).hom ≫ _) ≫ _
    simp only [EndReading.pullUnitApp, Iso.trans_hom, eqToIso.hom]
    exact rightUnitor_transport hu
      (R.unitCell_congr (endChainsMap_obj_push g h (SimplexCategory.δ (1 : Fin 2)) T)) _ _ _ _ _

end HigherFusion
