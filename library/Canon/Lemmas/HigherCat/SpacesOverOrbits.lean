import Canon.CobordismLurie.Equivariant
import Canon.Lemmas.AdditionalLemmas.PBordSegal.FibreInclusion
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.BorelDerived
import Canon.Lemmas.HigherCat.UniversalSpaceFiller

/-!
# Spaces with an action are spaces over the classifying space

Let a simplicial group `G` act freely on a simplicial set `E` in which all boundaries have fillers,
and let `B` be the simplicial set of its orbits.  The fibre product of `E` with a space over `B` is
a space with an action of `G`, and the orbits of the product of `E` with a space with an action form
a space over `B`.  Both constructions keep weak equivalences, and they are inverse to each other up
to natural weak equivalences.

## Main definitions

* `HigherCat.IsOrbitMap`: the map to the simplicial set of orbits.
* `HigherCat.bundleSpace`: from spaces over `B` to spaces with an action.
* `HigherCat.borelSpace`: from spaces with an action to spaces over `B`.

## Main results

* `HigherCat.isWeakEquivalence_orbitMap`: the orbits of free actions.
* `HigherCat.isEquivariantWeakEquivalence_bundleCounit`, `HigherCat.isWeakEquivalence_borelUnit`:
  the two constructions are inverse to each other.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open AdditionalLemmas.PBordSegal CobordismLurie Published2.SharpMap
open HigherCat.homotopyFixedPoints (universalSpace)

namespace HigherCat

variable {G P P' E B : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P'] [ModObj G E]

variable (G) in
/-- The map `π` is the one from `E` to its orbits. -/
structure IsOrbitMap (π : E ⟶ B) : Prop where
  surjective (n : SimplexCategoryᵒᵖ) (b : B.obj n) : ∃ e, π.app n e = b
  eq_iff {n : SimplexCategoryᵒᵖ} {e e' : E.obj n} :
    π.app n e = π.app n e' ↔ ∃ g, smulApp G E g e = e'

section Bundle

variable {π : E ⟶ B} (hπ : IsOrbitMap G π) (hE : IsLevelwiseFree G E)

include hπ hE

/-- A map to the orbits of a free action that lifts has a trivial bundle. -/
theorem IsOrbitMap.isPullback {Y : SSet.{u}} (x : Y ⟶ E) :
    IsPullback (lift (snd Y G) (fst Y G ≫ x) ≫ ModObj.smul (M := G) (X := E)) (fst Y G)
      π (x ≫ π) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun z w h => ?_, fun p y h => ?_⟩
  · ext z
    exact (hπ.eq_iff.2 ⟨z.2, rfl⟩).symm
  · obtain ⟨y, g⟩ := z
    obtain ⟨y', g'⟩ := w
    obtain rfl : y = y' := h.2
    exact Prod.ext rfl (hE n _ h.1)
  · obtain ⟨g, hg⟩ := hπ.eq_iff.1 h.symm
    exact ⟨(y, g), hg, rfl⟩

/-- Base change along the map to the orbits of a free action keeps weak equivalences. -/
theorem IsOrbitMap.isSharp : IsSharp π := by
  refine isSharp_of_vertex fun n b v F T t ρ k r sq sq' => ?_
  obtain ⟨p, hp⟩ := hπ.surjective _ (SSet.yonedaEquiv b)
  let x : Δ[n] ⟶ E := SSet.yonedaEquiv.symm p
  have hx : x ≫ π = b := SSet.yonedaEquiv.injective
    ((congrArg (π.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv p)).trans hp)
  have h := hπ.isPullback hE x
  rw [hx] at h
  let w : Over.mk (v ≫ b) ⟶ Over.mk b := Over.homMk v
  refine (isWeakEquivalence_baseChange_iff w sq sq').1
    ((isWeakEquivalence_baseChange_iff w h (isPullback_whiskerRight v G)).2 ?_)
  let c : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact (isWeakEquivalence_of_homotopyInverse v c
    (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) (mk_id_eq_mk_const v c).symm
    ).tensor_right G

end Bundle

section Powers

variable (G)

/-- Translation of a family of simplices of `G` together with a simplex of a space. -/
def powerRel (X : SSet.{u}) [ModObj G X] (ι : Type) (n : SimplexCategoryᵒᵖ)
    (p q : (ι → G.obj n) × X.obj n) : Prop :=
  ∃ g, (fun i => mulApp G g (p.1 i), smulApp G X g p.2) = q

/-- The orbits of the products of a space with the powers of `G`. -/
def powerOrbits (X : SSet.{u}) [ModObj G X] : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj m :=
    { obj n := Quot (powerRel G X (Fin m.unop.len.succ) n)
      map θ := ↾Quot.map (fun p => (fun i => G.map θ (p.1 i), X.map θ p.2)) (by
        rintro p _ ⟨g, rfl⟩
        exact ⟨G.map θ g, Prod.ext (funext fun i => (map_mulApp G θ g (p.1 i)).symm)
          (map_smulApp G X θ g p.2).symm⟩)
      map_id n := by
        ext ⟨p⟩
        exact congrArg (Quot.mk _) (Prod.ext (funext fun i => Functor.map_id_apply G n (p.1 i))
          (Functor.map_id_apply X n p.2))
      map_comp θ τ := by
        ext ⟨p⟩
        exact congrArg (Quot.mk _) (Prod.ext (funext fun i => Functor.map_comp_apply G θ τ (p.1 i))
          (Functor.map_comp_apply X θ τ p.2)) }
  map θ :=
    { app n := ↾Quot.map (fun p => (fun i => p.1 (θ.unop.toOrderHom i), p.2)) (by
        rintro p _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩)
      naturality n m τ := by
        ext ⟨p⟩
        rfl }
  map_id m := by
    ext n ⟨p⟩
    rfl
  map_comp θ τ := by
    ext n ⟨p⟩
    rfl

/-- Their diagonal consists of the orbits of the product with the universal space. -/
noncomputable def diagPowerOrbits (X : SSet.{u}) [ModObj G X] :
    CobordismProgram.Bisimplicial.diag.obj (powerOrbits G X) ≅ orbitProd G (universalSpace G) X :=
  NatIso.ofComponents (fun n => Iso.refl (Quot (powerRel G X (Fin n.unop.len.succ) n)))
    fun θ => by
      ext ⟨p⟩
      rfl

/-- The map to the orbits. -/
def powerMk (X : SSet.{u}) [ModObj G X] (m : SimplexCategoryᵒᵖ) :
    (vertexPower.obj m).obj G ⊗ X ⟶ (powerOrbits G X).obj m where
  app n := ↾Quot.mk _

/-- The representatives of the orbits whose families begin with the unit. -/
def powerSection (X : SSet.{u}) [ModObj G X] (m : SimplexCategoryᵒᵖ) :
    (powerOrbits G X).obj m ⟶ (vertexPower.obj m).obj G ⊗ X where
  app n := ↾Quot.lift (fun p => (fun i => mulApp G (invApp G (p.1 0)) (p.1 i),
      smulApp G X (invApp G (p.1 0)) p.2)) (by
    rintro p _ ⟨g, rfl⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · dsimp only
      rw [invApp_mulApp_rev, mulApp_assoc, ← mulApp_assoc G _ g, invApp_mulApp, oneApp_mulApp]
    · dsimp only
      rw [invApp_mulApp_rev, mulApp_smulApp, ← mulApp_smulApp G X _ g, invApp_mulApp,
        oneApp_smulApp])
  naturality n n' θ := by
    ext ⟨p⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · exact ((map_mulApp G θ _ _).trans (congrArg₂ (mulApp G) (map_invApp G θ _) rfl)).symm
    · exact ((map_smulApp G X θ _ _).trans (congrArg₂ (smulApp G X) (map_invApp G θ _) rfl)).symm

/-- The representatives lie in the orbits. -/
theorem powerSection_comp_powerMk (X : SSet.{u}) [ModObj G X] (m : SimplexCategoryᵒᵖ) :
    powerSection G X m ≫ powerMk G X m = 𝟙 _ := by
  ext n ⟨p⟩
  exact (Quot.sound ⟨invApp G (p.1 0), rfl⟩).symm

variable {G}

/-- The orbits of the product with the universal space keep weak equivalences. -/
theorem isWeakEquivalence_orbitProdMap (f : P ⟶ P') [IsModHom G f] (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (CobordismLow.orbitProdMap (G := G) (universalSpace G) f) := by
  let α : powerOrbits G P ⟶ powerOrbits G P' :=
    { app m :=
        { app n := ↾Quot.map (fun p => (p.1, f.app n p.2)) (by
            rintro p _ ⟨g, rfl⟩
            exact ⟨g, Prod.ext rfl (CobordismLow.app_smulApp f g p.2).symm⟩)
          naturality n m θ := by
            ext ⟨p⟩
            exact congrArg (Quot.mk _) (Prod.ext rfl (NatTrans.naturality_apply f θ p.2 :)) }
      naturality m m' θ := by
        ext n ⟨p⟩
        rfl }
  have h := CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map α fun m W _ =>
    HomotopyClass.precomp_bijective_of_retract (powerSection G P m) (powerSection G P' m)
      (powerMk G P m) (powerMk G P' m) (f' := (vertexPower.obj m).obj G ◁ f)
      (by
        ext n ⟨p⟩
        · rfl
        · exact CobordismLow.app_smulApp f (invApp G (p.1 0)) p.2)
      rfl (powerSection_comp_powerMk G P m) (powerSection_comp_powerMk G P' m) W
      (hf.tensor_left _ W)
  have e : (diagPowerOrbits G P).hom ≫ CobordismLow.orbitProdMap (universalSpace G) f =
      CobordismProgram.Bisimplicial.diag.map α ≫ (diagPowerOrbits G P').hom := by
    ext n ⟨p⟩
    rfl
  refine (isWeakEquivalence_of_isIso (diagPowerOrbits G P).hom).of_comp_left ?_
  rw [e]
  exact h.comp (isWeakEquivalence_of_isIso (diagPowerOrbits G P').hom)

end Powers

section Orbits

/-- The projection from the orbits of a product to the orbits of the second factor. -/
def orbitSnd (G E P : SSet.{u}) [GrpObj G] [ModObj G E] [ModObj G P] :
    orbitProd G E P ⟶ orbitSSet G P :=
  letI := tensorModObj G E P
  { app n := ↾Quot.map (fun p => p.2) (by
      rintro p _ ⟨g, rfl⟩
      exact ⟨g, rfl⟩)
    naturality n m θ := by
      ext ⟨p⟩
      rfl }

/-- The orbits of the product of a free action with a simplicial set in which all boundaries have
fillers. -/
theorem isWeakEquivalence_orbitSnd (hP : IsLevelwiseFree G P)
    (hE : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ E), ∃ g : Δ[n] ⟶ E, ∂Δ[n].ι ≫ g = f) :
    IsWeakEquivalence (orbitSnd G E P) := by
  let s : orbitProd G E P ⟶ orbitProd G P E :=
    letI := tensorModObj G E P
    letI := tensorModObj G P E
    { app n := ↾Quot.map (fun p => (p.2, p.1)) (by
        rintro p _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩)
      naturality n m θ := by
        ext ⟨p⟩
        rfl }
  have hs : IsIso s := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ e
      obtain ⟨g, hg⟩ := @orbitRel_of_mk_eq _ _ _ (tensorModObj G P E) _ _ _ e
      exact Quot.sound ⟨g, Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩
    · rintro ⟨p⟩
      exact ⟨orbitPair G E P p.2 p.1, rfl⟩
  have h : s ≫ orbitFst G P E = orbitSnd G E P := by
    ext n ⟨p⟩
    rfl
  exact h ▸ (isWeakEquivalence_of_isIso s).comp
    (isWeakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_orbitFst hP hE))

/-- **On free actions orbits keep weak equivalences.** -/
theorem isWeakEquivalence_orbitMap (f : P ⟶ P') [IsModHom G f] (hP : IsLevelwiseFree G P)
    (hP' : IsLevelwiseFree G P') (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (CobordismLow.orbitMap (G := G) f) := by
  refine (isWeakEquivalence_orbitSnd hP (exists_universalSpace_boundary_filler G)).of_comp_left ?_
  have h : orbitSnd G (universalSpace G) P ≫ CobordismLow.orbitMap f =
      CobordismLow.orbitProdMap (universalSpace G) f ≫ orbitSnd G (universalSpace G) P' := by
    ext n ⟨p⟩
    rfl
  rw [h]
  exact (isWeakEquivalence_orbitProdMap f hf).comp
    (isWeakEquivalence_orbitSnd hP' (exists_universalSpace_boundary_filler G))

end Orbits

section Comparison

variable {π : E ⟶ B} (hπ : IsOrbitMap G π)

/-- The orbits of the product of `E` with a space with an action, over the orbits of `E`. -/
def borelSpace : Mod SSet.{u} G ⥤ Over B where
  obj X := Over.mk (Y := orbitProd G E X.X)
    (letI := tensorModObj G E X.X
    { app n := ↾Quot.lift (fun p => π.app n p.1) (by
        rintro p _ ⟨g, rfl⟩
        exact hπ.eq_iff.2 ⟨g, rfl⟩)
      naturality n m θ := by
        ext ⟨p⟩
        exact NatTrans.naturality_apply π θ p.1 })
  map f := Over.homMk (CobordismLow.orbitProdMap E f.hom) (by
    ext n ⟨p⟩
    rfl)
  map_id X := by
    ext n ⟨x⟩
    rfl
  map_comp f g := by
    ext n ⟨x⟩
    rfl

/-- The fibre product of `E` with a space over the orbits of `E`. -/
def bundleSpace : Over B ⥤ Mod SSet.{u} G where
  obj Y :=
    { X := (fibreProduct π Y.hom).toSSet
      mod :=
        { smul :=
            { app n := ↾fun z => ⟨(smulApp G E z.1 z.2.1.1, z.2.1.2),
                (hπ.eq_iff.2 ⟨z.1, rfl⟩).symm.trans z.2.2⟩
              naturality n m θ := by
                ext z
                exact Subtype.ext (Prod.ext (map_smulApp G E θ _ _).symm rfl) }
          one_smul := by
            ext n z
            exact Subtype.ext (Prod.ext (oneApp_smulApp G E z.2.1.1) rfl)
          mul_smul := by
            ext n z
            exact Subtype.ext (Prod.ext (mulApp_smulApp G E z.1.1 z.1.2 z.2.1.1) rfl) } }
  map {Y Z} f := borelHomotopyColimit.homMk G
    { app n := ↾fun z => ⟨(z.1.1, f.left.app n z.1.2), z.2.trans
        (congrArg (fun φ => φ.app n z.1.2) (Over.w f)).symm⟩
      naturality n m θ := by
        ext z
        exact Subtype.ext (Prod.ext rfl (NatTrans.naturality_apply f.left θ z.1.2 :)) }
    fun _ _ _ => rfl
  map_id _ := rfl
  map_comp _ _ := rfl

variable (hE : IsLevelwiseFree G E)

include hE

/-- The fibre products with weakly equivalent spaces are weakly equivalent. -/
theorem isEquivariantWeakEquivalence_bundleSpace_map {Y Z : Over B} (f : Y ⟶ Z)
    (hf : IsWeakEquivalence f.left) :
    IsEquivariantWeakEquivalence ((bundleSpace hπ).map f) := by
  refine isWeakEquivalence_of_isSharp (hπ.isSharp hE) hf (isPullback_fibreProduct _ Z.hom)
    (.of_right (v₁₁ := (fibreProduct π Y.hom).ι ≫ snd _ _) ?_ rfl (isPullback_fibreProduct _ Z.hom))
  rw [Over.w]
  exact isPullback_fibreProduct _ Y.hom

/-- The orbits of the products with weakly equivalent spaces are weakly equivalent. -/
theorem isWeakEquivalence_borelSpace_map {X Y : Mod SSet.{u} G} (f : X ⟶ Y)
    (hf : IsEquivariantWeakEquivalence f) : IsWeakEquivalence ((borelSpace hπ).map f).left := by
  let _ := tensorModObj G E X.X
  let _ := tensorModObj G E Y.X
  have : IsModHom G (E ◁ f.hom) := (isModHom_iff_smulApp G _ _ _).2 fun n g p =>
    Prod.ext rfl (CobordismLow.app_smulApp f.hom g p.2)
  exact isWeakEquivalence_orbitMap (E ◁ f.hom) (fun n p g g' h => hE n p.1 (congrArg Prod.fst h))
    (fun n p g g' h => hE n p.1 (congrArg Prod.fst h)) (hf.tensor_left E)

/-- A simplex of the fibre product with the space of orbits of `E ⊗ X` comes from exactly one
simplex of `X`. -/
theorem existsUnique_orbitPair_eq {X : Mod SSet.{u} G} {n : SimplexCategoryᵒᵖ}
    (z : ((borelSpace hπ ⋙ bundleSpace hπ).obj X).X.obj n) :
    ∃! x, z.1.2 = orbitPair G E X.X z.1.1 x := by
  refine existsUnique_orbitPair hE z.1.1 z.1.2 ?_
  obtain ⟨⟨e, w⟩, h⟩ := z
  obtain ⟨p, rfl⟩ := Quot.exists_rep w
  obtain ⟨g, hg⟩ := hπ.eq_iff.1 h
  exact (Quot.sound ⟨g, hg⟩).symm

/-- The simplex of `X`. -/
noncomputable def bundleValue {X : Mod SSet.{u} G} {n : SimplexCategoryᵒᵖ}
    (z : ((borelSpace hπ ⋙ bundleSpace hπ).obj X).X.obj n) : X.X.obj n :=
  (existsUnique_orbitPair_eq hπ hE z).choose

/-- The orbit of this simplex is the given one. -/
theorem orbitPair_bundleValue {X : Mod SSet.{u} G} {n : SimplexCategoryᵒᵖ}
    (z : ((borelSpace hπ ⋙ bundleSpace hπ).obj X).X.obj n) :
    z.1.2 = orbitPair G E X.X z.1.1 (bundleValue hπ hE z) :=
  (existsUnique_orbitPair_eq hπ hE z).choose_spec.1

/-- The simplex of `X` is determined by its orbit. -/
theorem bundleValue_eq {X : Mod SSet.{u} G} {n : SimplexCategoryᵒᵖ}
    (z : ((borelSpace hπ ⋙ bundleSpace hπ).obj X).X.obj n) {x : X.X.obj n}
    (h : z.1.2 = orbitPair G E X.X z.1.1 x) : bundleValue hπ hE z = x :=
  ((existsUnique_orbitPair_eq hπ hE z).choose_spec.2 x h).symm

/-- The map from the fibre product with the orbits of `E ⊗ X` to `X`. -/
noncomputable def bundleCounit : borelSpace hπ ⋙ bundleSpace hπ ⟶ 𝟭 _ where
  app X := borelHomotopyColimit.homMk G
    { app n := ↾bundleValue hπ hE
      naturality n m θ := by
        ext z
        exact bundleValue_eq hπ hE _
          (congrArg ((orbitProd G E X.X).map θ) (orbitPair_bundleValue hπ hE z)) }
    fun n g z => bundleValue_eq hπ hE _ ((orbitPair_bundleValue hπ hE z).trans
      (orbitPair_smul G E X.X g z.1.1 (bundleValue hπ hE z)).symm)
  naturality X Y f := by
    refine Mod.hom_ext _ _ ?_
    ext n z
    exact bundleValue_eq hπ hE _
      (congrArg ((CobordismLow.orbitProdMap E f.hom).app n) (orbitPair_bundleValue hπ hE z))

/-- The point of the orbits of `E` times the fibre product that a lift of a simplex gives. -/
def diagonalPoint {Y : Over B} {n : SimplexCategoryᵒᵖ} (e : E.obj n) (y : Y.left.obj n)
    (h : π.app n e = Y.hom.app n y) : ((bundleSpace hπ ⋙ borelSpace hπ).obj Y).left.obj n :=
  orbitPair G E ((bundleSpace hπ).obj Y).X e ⟨(e, y), h⟩

omit hE in
/-- It does not depend on the lift. -/
theorem diagonalPoint_eq {Y : Over B} {n : SimplexCategoryᵒᵖ} {e e' : E.obj n} {y : Y.left.obj n}
    (h : π.app n e = Y.hom.app n y) (h' : π.app n e' = Y.hom.app n y) :
    diagonalPoint hπ e y h = diagonalPoint hπ e' y h' := by
  obtain ⟨g, rfl⟩ := hπ.eq_iff.1 (h.trans h'.symm)
  exact (orbitPair_smul G E ((bundleSpace hπ).obj Y).X g e ⟨(e, y), h⟩).symm

/-- The map from a space over `B` to the orbits of `E` times its fibre product with `E`. -/
noncomputable def borelUnit : 𝟭 _ ⟶ bundleSpace hπ ⋙ borelSpace hπ where
  app Y := Over.homMk
    { app n := ↾fun y => diagonalPoint hπ (hπ.surjective n (Y.hom.app n y)).choose y
        (hπ.surjective n (Y.hom.app n y)).choose_spec
      naturality n m θ := by
        ext y
        have h := (hπ.surjective n (Y.hom.app n y)).choose_spec
        exact diagonalPoint_eq hπ (e' := E.map θ _) _ ((NatTrans.naturality_apply π θ _).trans
          ((congrArg (B.map θ) h).trans (NatTrans.naturality_apply Y.hom θ y).symm)) }
    (by
      ext n y
      exact (hπ.surjective n (Y.hom.app n y)).choose_spec)
  naturality Y Z f := by
    ext n y
    exact diagonalPoint_eq hπ _ ((hπ.surjective n (Y.hom.app n y)).choose_spec.trans
      (congrArg (fun φ => φ.app n y) (Over.w f)).symm)

variable (hE' : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ E), ∃ g : Δ[n] ⟶ E, ∂Δ[n].ι ≫ g = f)

include hE'

/-- **The space with an action is recovered from its space over `B`.** -/
theorem isEquivariantWeakEquivalence_bundleCounit (X : Mod SSet.{u} G) :
    IsEquivariantWeakEquivalence ((bundleCounit hπ hE).app X) := by
  let γ : X.X ⊗ E ⟶ ((borelSpace hπ ⋙ bundleSpace hπ).obj X).X :=
    { app n := ↾fun p => ⟨(p.2, orbitPair G E X.X p.2 p.1), rfl⟩ }
  have h : γ ≫ ((bundleCounit hπ hE).app X).hom = fst _ _ := by
    ext n p
    exact bundleValue_eq hπ hE _ rfl
  have hγ : IsIso γ := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun n => (isIso_iff_bijective _).2 ⟨fun p q e => ?_, fun z => ?_⟩
    · exact Prod.ext ((bundleValue_eq hπ hE (γ.app n p) rfl).symm.trans
        ((congrArg (bundleValue hπ hE) e).trans (bundleValue_eq hπ hE _ rfl)))
        (congrArg (fun z => z.1.1) e)
    · exact ⟨(bundleValue hπ hE z, z.1.1),
        Subtype.ext (Prod.ext rfl (orbitPair_bundleValue hπ hE z).symm)⟩
  refine (isWeakEquivalence_of_isIso γ).of_comp_left ?_
  rw [h]
  refine isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨g, hg⟩ := hE' n (f ≫ snd _ E)
  exact ⟨⟨{ l := lift b g
            fac_left := CartesianMonoidalCategory.hom_ext _ _
              (by rw [Category.assoc, lift_fst, sq.w]) (by rw [Category.assoc, lift_snd, hg])
            fac_right := lift_fst _ _ }⟩⟩

/-- **The space over `B` is recovered from its space with an action.** -/
theorem isWeakEquivalence_borelUnit (Y : Over B) :
    IsWeakEquivalence ((borelUnit hπ).app Y).left := by
  let P := ((bundleSpace hπ).obj Y).X
  let k : orbitSSet G P ⟶ Y.left :=
    { app n := ↾Quot.lift (fun z => z.1.2) (by
        rintro z _ ⟨g, rfl⟩
        rfl)
      naturality n m θ := by
        ext ⟨p⟩
        rfl }
  have h : ((borelUnit hπ).app Y).left ≫ orbitSnd G E P ≫ k = 𝟙 _ := by
    ext n y
    rfl
  have hk : IsIso k := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun n => (isIso_iff_bijective _).2 ⟨?_, fun y => ?_⟩
    · rintro ⟨z⟩ ⟨w⟩ e
      have e' : z.1.2 = w.1.2 := e
      obtain ⟨g, hg⟩ := hπ.eq_iff.1 ((z.2.trans (congrArg (Y.hom.app n) e')).trans w.2.symm)
      exact Quot.sound ⟨g, Subtype.ext (Prod.ext hg e')⟩
    · obtain ⟨e, he⟩ := hπ.surjective n (Y.hom.app n y)
      exact ⟨Quot.mk _ ⟨(e, y), he⟩, rfl⟩
  have hP : IsLevelwiseFree G P := fun n z g g' e => hE n z.1.1 (congrArg (fun w => w.1.1) e)
  refine ((isWeakEquivalence_orbitSnd hP hE').comp (isWeakEquivalence_of_isIso k)).of_comp_right ?_
  exact (congrArg IsWeakEquivalence h).mpr (isWeakEquivalence_id _)

end Comparison

end HigherCat
