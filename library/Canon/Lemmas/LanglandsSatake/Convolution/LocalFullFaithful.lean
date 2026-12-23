import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction

/-!
# Functors on sheaves of modules which are fully faithful on an open cover

Let `L` be a functor on the modules over a sheaf of rings on `X`, `P` a property of modules and
`U i` an open cover with restriction functors `ρ V` on the target. Write `E_V N` for the extension
`j_* j^* N` from `V`. If `L` of the unit `N ⟶ E_V N` is invertible over `U i` and the maps
`M ⟶ E_V N` are, for `V` a member of the cover, the maps `L M ⟶ L (E_V N)` over `V`, and for an
intersection of two members inject into them, then `L` is fully faithful on `P`: a map of images
gives on each member a map into the extension, these agree on the intersections and glue.

This is the shape of the full faithfulness of a functor which locally is an inverse image along
a projection followed by a closed immersion, as the lift of modules on lattices to graphs.

## Main results

* `LanglandsSatake.existsUnique_comp_extendFromOpenUnit`: maps into extensions glue.
* `LanglandsSatake.bijective_map_of_local`: the criterion.
-/

noncomputable section

universe v₁ v₂ u₁ u₂ u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands

namespace LanglandsSatake

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {ι : Type*} {U : ι → Opens X}

/-- The unit into a smaller extension factors through the larger one. -/
theorem extendFromOpenUnit_comp_map {D D' : Opens X} (h : D' ≤ D) (N : SheafOfModules.{u} R) :
    (extendFromOpenUnit D R).app N ≫ (extendFromOpenMap R h).app N =
      (extendFromOpenUnit D' R).app N :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
    LinearMap.ext fun x => resHom_resHom N (inf_le_inf_right W.unop h) inf_le_right x

/-- **Maps into a module are compatible families of maps into its extensions from an open
cover.** -/
theorem existsUnique_comp_extendFromOpenUnit (hU : ⨆ i, U i = ⊤) {M N : SheafOfModules.{u} R}
    (h : ∀ i, M ⟶ (extendFromOpen (U i) R).obj N)
    (hh : ∀ i j, h i ≫ (extendFromOpenMap R (inf_le_left : U i ⊓ U j ≤ U i)).app N =
      h j ≫ (extendFromOpenMap R (inf_le_right : U i ⊓ U j ≤ U j)).app N) :
    ∃! g : M ⟶ N, ∀ i, g ≫ (extendFromOpenUnit (U i) R).app N = h i := by
  let F := (SheafOfModules.toSheaf R).obj N
  have hcov : ∀ W : Opens X, W ≤ ⨆ i, U i ⊓ W := fun W x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Set.mem_univ x) : x ∈ ⨆ i, U i)
    exact Opens.mem_iSup.2 ⟨i, hi, hx⟩
  let φ : ∀ (W : Opens X), M.val.obj (op W) → ∀ i, N.val.obj (op (U i ⊓ W)) :=
    fun W s i => (h i).val.app (op W) s
  have hφ : ∀ (W : Opens X) (s : M.val.obj (op W)) (i j : ι),
      resHom N (inf_le_inf_right W (inf_le_left : U i ⊓ U j ≤ U i)) (φ W s i) =
        resHom N (inf_le_inf_right W (inf_le_right : U i ⊓ U j ≤ U j)) (φ W s j) :=
    fun W s i j => congr(($(hh i j)).val.app (op W) s)
  have hsep : ∀ (W : Opens X) (a b : N.val.obj (op W)),
      (∀ i, resHom N (inf_le_right : U i ⊓ W ≤ W) a = resHom N inf_le_right b) → a = b :=
    fun W a b hab => TopCat.Sheaf.eq_of_locally_eq' F (fun i => U i ⊓ W) W
      (fun i => homOfLE inf_le_right) (hcov W) a b hab
  have hglue : ∀ (W : Opens X) (s : M.val.obj (op W)), ∃ t : N.val.obj (op W),
      ∀ i, resHom N (inf_le_right : U i ⊓ W ≤ W) t = φ W s i := fun W s => by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' F (fun i => U i ⊓ W) W
      (fun i => homOfLE inf_le_right) (hcov W) (φ W s) (fun i j => by
        have e := congrArg (resHom N (le_inf (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right) :
            (U i ⊓ W) ⊓ (U j ⊓ W) ≤ (U i ⊓ U j) ⊓ W)) (hφ W s i j)
        rw [resHom_resHom, resHom_resHom] at e
        exact e)
    exact ⟨t, ht⟩
  choose g hg using hglue
  let g₀ : M ⟶ N := homOfApp
    (fun W => AddMonoidHom.mk' (g W) fun s t => hsep W _ _ fun i => by
      rw [map_add, hg, hg, hg]
      exact map_add ((h i).val.app (op W)).hom s t)
    (fun {W V} hVW s => hsep V _ _ fun i => by
      refine (hg V _ i).trans ?_
      refine (PresheafOfModules.naturality_apply (h i).val (homOfLE hVW).op s).trans ?_
      refine Eq.trans ?_ (resHom_resHom N (inf_le_right : U i ⊓ V ≤ V) hVW _).symm
      refine (congrArg (resHom N (inf_le_inf_left (U i) hVW)) (hg W s i).symm).trans ?_
      exact resHom_resHom N _ _ _)
    (fun W r s => hsep W _ _ fun i => by
      refine (hg W _ i).trans ?_
      refine Eq.trans ?_ (resHom_smul N _ r _).symm
      refine Eq.trans ?_ (congrArg (fun y : N.val.obj (op (U i ⊓ W)) =>
        R.obj.map (homOfLE inf_le_right).op r • y) (hg W s i).symm)
      exact map_smul ((h i).val.app (op W)).hom r s)
  refine ⟨g₀, fun i => ?_, fun g' hg' => ?_⟩
  · exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
      LinearMap.ext fun s => hg W.unop s i
  · exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
      LinearMap.ext fun s => hsep W.unop _ _ fun i =>
        (congr(($(hg' i)).val.app W s) : _).trans (hg W.unop s i).symm

variable {D : Type u₁} [Category.{v₁} D] (L : SheafOfModules.{u} R ⥤ D)
  (P : ObjectProperty (SheafOfModules.{u} R))
  {B : Opens X → Type u₂} [∀ V, Category.{v₂} (B V)] (ρ : ∀ V, D ⥤ B V)

/-- **A functor fully faithful on an open cover is fully faithful.** -/
theorem bijective_map_of_local (hU : ⨆ i, U i = ⊤)
    (hmono : ∀ ⦃V W : Opens X⦄, V ≤ W → ∀ ⦃A C : D⦄ (a b : A ⟶ C),
      (ρ W).map a = (ρ W).map b → (ρ V).map a = (ρ V).map b)
    (hjoint : ∀ ⦃M N : SheafOfModules.{u} R⦄, P M → P N → ∀ a b : L.obj M ⟶ L.obj N,
      (∀ i, (ρ (U i)).map a = (ρ (U i)).map b) → a = b)
    (hiso : ∀ i N, P N → IsIso ((ρ (U i)).map (L.map ((extendFromOpenUnit (U i) R).app N))))
    (hbij : ∀ i ⦃M N : SheafOfModules.{u} R⦄, P M → P N →
      Function.Bijective fun h : M ⟶ (extendFromOpen (U i) R).obj N => (ρ (U i)).map (L.map h))
    (hinj : ∀ i j ⦃M N : SheafOfModules.{u} R⦄, P M → P N → Function.Injective
      fun h : M ⟶ (extendFromOpen (U i ⊓ U j) R).obj N => (ρ (U i ⊓ U j)).map (L.map h))
    {M N : SheafOfModules.{u} R} (hM : P M) (hN : P N) :
    Function.Bijective fun g : M ⟶ N => L.map g := by
  refine ⟨fun g g' e => ?_, fun f => ?_⟩
  · refine (existsUnique_comp_extendFromOpenUnit hU
      (fun i => g ≫ (extendFromOpenUnit (U i) R).app N) fun i j => ?_).unique (fun i => rfl)
      fun i => (hbij i hM hN).1 ?_
    · simp only [Category.assoc, extendFromOpenUnit_comp_map]
    · change (ρ (U i)).map (L.map _) = (ρ (U i)).map (L.map _)
      rw [L.map_comp, L.map_comp, show L.map g = L.map g' from e]
  have he := fun i => (hbij i hM hN).2
    ((ρ (U i)).map (f ≫ L.map ((extendFromOpenUnit (U i) R).app N)))
  choose h hh using he
  have key : ∀ i {V : Opens X} (hV : V ≤ U i),
      (ρ V).map (L.map (h i ≫ (extendFromOpenMap R hV).app N)) =
        (ρ V).map (f ≫ L.map ((extendFromOpenUnit V R).app N)) := fun i V hV => by
    rw [L.map_comp, Functor.map_comp, hmono hV _ _ (hh i), ← Functor.map_comp, Category.assoc,
      ← L.map_comp, extendFromOpenUnit_comp_map]
  obtain ⟨g, hg, -⟩ := existsUnique_comp_extendFromOpenUnit hU h fun i j =>
    hinj i j hM hN ((key i inf_le_left).trans (key j inf_le_right).symm)
  refine ⟨g, hjoint hM hN _ _ fun i => ?_⟩
  have := hiso i N hN
  rw [← cancel_mono ((ρ (U i)).map (L.map ((extendFromOpenUnit (U i) R).app N))),
    ← (ρ (U i)).map_comp, ← (ρ (U i)).map_comp, ← L.map_comp, hg i]
  exact hh i

end LanglandsSatake

end
