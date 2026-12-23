import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.RowAlgZero
import Canon.Lemmas.HigherCat.UpleSubspace

/-!
# The objects of every row are those of the row at `(0, …, 0)`

In the `Γ`-object of composite algebras in a family of rows, the algebras of every row are
the images of the composite algebras of the row at `(0, …, 0)`.  So every point of a level
whose first entries are `0` is the degenerate image of a point of the level `(0, …, 0)`, and
in a `Γ`-object presented by rows every cell between objects is joined by a path to a
degenerate one.

## Main results

* `HigherCat.mem_range_core_ihom_point_iff`: the chains of no maps in a simplicial subset.
* `HigherCat.exists_map_toZero_of_isAlgRows`: the points of the levels `(0, l)` of the
  `Γ`-object of composite algebras in rows are degenerate.
* `HigherCat.surjective_mapπ₀_map_toZero_of_isRowPresentation`: in a `Γ`-object presented by
  rows the cells between objects are degenerate up to paths.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n m : ℕ}

/-- The map from `C` to the simplicial set of maps from the point to `C` that sends a simplex
to the map with that value is an isomorphism. -/
instance isIso_curry_snd_point (C : SSet.{u}) :
    IsIso (MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) C)) :=
  isIso_curry_snd (stdSimplex.obj₀Equiv.symm 0)
    (fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _) C

/-- The chains of no maps in a simplicial subset `A` of `H`: a vertex of the image of the core
of the simplicial set of maps from the point to `A` is the constant map at a vertex of `A`. -/
theorem mem_range_core_ihom_point_iff {H : SSet.{u}} (A : H.Subcomplex)
    (w : ((ihom (stdSimplex.{u}.obj ⦋0⦌)).obj H) _⦋0⦌) :
    w ∈ (Subcomplex.range
        ((core ((ihom (stdSimplex.{u}.obj ⦋0⦌)).obj (A : SSet.{u}))).ι ≫
          (ihom (stdSimplex.{u}.obj ⦋0⦌)).map A.ι)).obj (op ⦋0⦌) ↔
      ∃ x ∈ A.obj (op ⦋0⦌),
        (MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) H)).app _ x = w := by
  have hnat := curry_snd_comp_map (stdSimplex.{u}.obj ⦋0⦌) A.ι
  constructor
  · rintro ⟨c, rfl⟩
    let x := (inv (MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) (A : SSet.{u})))).app _ c.1
    have hx : (MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) (A : SSet.{u}))).app _ x =
        c.1 :=
      congrArg (fun φ : (ihom (stdSimplex.{u}.obj ⦋0⦌)).obj (A : SSet.{u}) ⟶ _ => φ.app _ c.1)
        (IsIso.inv_hom_id (MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) (A : SSet.{u}))))
    refine ⟨x.1, x.2, ?_⟩
    have h1 := congrArg (fun φ : (A : SSet.{u}) ⟶ _ => φ.app _ x) hnat
    exact h1.symm.trans (congrArg (((ihom (stdSimplex.{u}.obj ⦋0⦌)).map A.ι).app _) hx)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨(MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) (A : SSet.{u}))).app _ ⟨x, hx⟩,
      vertex_mem_core _ _⟩, ?_⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⟶ _ => φ.app _ ⟨x, hx⟩) hnat

/-- The constant map at the image of a vertex is the image of the constant map. -/
theorem curry_snd_app_app {C D : SSet.{u}} (φ : C ⟶ D) (c : C _⦋0⦌) :
    ((ihom (stdSimplex.{u}.obj ⦋0⦌)).map φ).app _
        ((MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) C)).app _ c) =
      (MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) D)).app _ (φ.app _ c) :=
  congrArg (fun ψ : C ⟶ _ => ψ.app _ c) (curry_snd_comp_map (stdSimplex.{u}.obj ⦋0⦌) φ)

/-- Chains of no maps in a simplicial subset `A` all of whose vertices come, along `g`, from
vertices of a simplicial subset `A₀` come from chains of no maps in `A₀`. -/
theorem exists_mem_range_core_of_le_fullSubcomplex {X₀ X Z : SSet.{u}} (g : X₀ ⟶ Z) (e : X ⟶ Z)
    (A₀ : X₀.Subcomplex) (A : X.Subcomplex)
    (hA : A ≤ fullSubcomplex X (((A₀.image g).preimage e).obj (op ⦋0⦌)))
    (w : ((ihom (stdSimplex.{u}.obj ⦋0⦌)).obj X) _⦋0⦌)
    (hw : w ∈ (Subcomplex.range
        ((core ((ihom (stdSimplex.{u}.obj ⦋0⦌)).obj (A : SSet.{u}))).ι ≫
          (ihom (stdSimplex.{u}.obj ⦋0⦌)).map A.ι)).obj (op ⦋0⦌)) :
    ∃ w₀ ∈ (Subcomplex.range
        ((core ((ihom (stdSimplex.{u}.obj ⦋0⦌)).obj (A₀ : SSet.{u}))).ι ≫
          (ihom (stdSimplex.{u}.obj ⦋0⦌)).map A₀.ι)).obj (op ⦋0⦌),
      ((ihom (stdSimplex.{u}.obj ⦋0⦌)).map g).app _ w₀ =
        ((ihom (stdSimplex.{u}.obj ⦋0⦌)).map e).app _ w := by
  obtain ⟨x, hx, rfl⟩ := (mem_range_core_ihom_point_iff A w).1 hw
  obtain ⟨a, ha, hax⟩ := (vertex_mem_fullSubcomplex_iff x).1 (hA _ hx)
  refine ⟨(MonoidalClosed.curry (snd (stdSimplex.{u}.obj ⦋0⦌) X₀)).app _ a,
    (mem_range_core_ihom_point_iff A₀ _).2 ⟨a, ha, rfl⟩, ?_⟩
  rw [curry_snd_app_app, curry_snd_app_app]
  exact congrArg _ hax

/-- The algebras of any row come from the row at `(0, …, 0)`. -/
theorem rowAlg_le_fullSubcomplex_image_rowAlg_zeroIndex
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    rowAlg π n k I l ≤ fullSubcomplex _
      ((((rowAlg π n k I (zeroIndex m)).image
        ((ihom (NDelta.over.{u} I)).map ((deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
          (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n))).preimage
        ((ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι)).obj (op ⦋0⦌)) := by
  rw [rowAlg_zeroIndex]
  exact inf_le_right

/-- At a multi-index `T` equal to `(0, …, 0)`, every chain of no maps between algebras in the
row `π l` is the image, under the degeneracy from the row at `(0, …, 0)`, of a chain of no
maps between composite algebras of that row. -/
theorem exists_mem_rowAlgLevel_zeroIndex {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (l : Fin m → SimplexCategory) {T : Fin (n + 1) → SimplexCategory}
    (hT : T = zeroIndex (n + 1)) (φ : T ⟶ zeroIndex (n + 1))
    (w : (((algAmbient n).obj (deltaPower (π.app (op l)) n k : SSet.{u})).obj (op T)) _⦋0⦌)
    (hw : w ∈ (rowAlgLevel π n k ((initFunctor n).obj T) l (T (Fin.last n))).obj (op ⦋0⦌)) :
    ∃ w₀ ∈ (rowAlgLevel π n k ((initFunctor n).obj (zeroIndex (n + 1))) (zeroIndex m)
        (zeroIndex (n + 1) (Fin.last n))).obj (op ⦋0⦌),
      (((algAmbient n).obj ((ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op l)) ⊗
          NDelta.{u} n)).map φ.op).app _
        ((((algAmbient n).map ((deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
          (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n)).app
            (op (zeroIndex (n + 1)))).app _ w₀) =
        (((algAmbient n).map (deltaPower (π.app (op l)) n k).ι).app (op T)).app _ w := by
  subst hT
  obtain rfl : φ = 𝟙 _ := hom_zeroIndex_ext _ _
  rw [op_id, CategoryTheory.Functor.map_id]
  exact exists_mem_range_core_of_le_fullSubcomplex _ _ _ _
    (rowAlg_le_fullSubcomplex_image_rowAlg_zeroIndex π n k _ l) w hw

/-- The maps of the `Γ`-object of all maps into the powers of the rows, at `⟨k⟩`: first the
map between the rows, then the map in the first `n + 1` entries. -/
theorem rowsAmbient_obj_map (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ)
    (k : SegalGamma) {K K' : Fin (n + 1 + m) → SimplexCategory} (f : K ⟶ K') :
    ((rowsAmbient 𝒱 n).obj k).map f.op =
      ((algAmbient n).map ((ihom (gammaUnder.{u}.obj (op k))).map
          (𝒱.map ((dropFunctor (n + 1) m).map f).op) ▷ NDelta.{u} n)).app
          (op ((takeFunctor (n + 1) m).obj K')) ≫
        ((algAmbient n).obj ((ihom (gammaUnder.{u}.obj (op k))).obj
          (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) ⊗ NDelta.{u} n)).map
            ((takeFunctor (n + 1) m).map f).op :=
  rfl

/-- In the `Γ`-object of composite algebras in rows, every point of a level whose first
`n + 1` entries are `0` is the degenerate image of a point of the level `(0, …, 0)`: the
algebras of every row are those of the row at `(0, …, 0)`. -/
theorem exists_map_toZero_of_isAlgRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsAlgRows π n Y)
    (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory)
    (hK : (takeFunctor (n + 1) m).obj K = zeroIndex (n + 1))
    (y : ((Y.obj k).obj (op K)) _⦋0⦌) :
    ∃ y₀ : ((Y.obj k).obj (op (zeroIndex (n + 1 + m)))) _⦋0⦌,
      ((Y.obj k).map (toZero K).op).app _ y₀ = y := by
  obtain ⟨ι, hι⟩ := h
  have hy : ((ι.app k).app (op K)).app _ y ∈
      (Subcomplex.range ((ι.app k).app (op K))).obj _ := ⟨y, rfl⟩
  rw [(hι k K).2] at hy
  obtain ⟨w, hw, hwy⟩ := hy
  obtain ⟨w₀, hw₀, h0⟩ := exists_mem_rowAlgLevel_zeroIndex π n k
    ((dropFunctor (n + 1) m).obj K) hK ((takeFunctor (n + 1) m).map (toZero K)) w hw
  have hr : (((algAmbient n).map (deltaPower (π.app (op (zeroIndex m))) n k).ι).app
      (op (zeroIndex (n + 1)))).app _ w₀ ∈
      (Subcomplex.range ((ι.app k).app (op (zeroIndex (n + 1 + m))))).obj _ := by
    rw [(hι k (zeroIndex (n + 1 + m))).2]
    exact ⟨w₀, hw₀, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hr
  refine ⟨y₀, ?_⟩
  have hm := (hι k K).1
  have hinj : Function.Injective (((ι.app k).app (op K)).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 hm) (op ⦋0⦌))
  apply hinj
  have hnat := congrArg (fun ψ => ψ.app (op ⦋0⦌) y₀) ((ι.app k).naturality (toZero K).op)
  refine hnat.trans ?_
  refine Eq.trans ?_ hwy
  have hd : (dropFunctor (n + 1) m).map (toZero K) = toZero ((dropFunctor (n + 1) m).obj K) :=
    hom_zeroIndex_ext _ _
  refine Eq.trans ?_ h0
  have h3 : (algAmbient n).map ((deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
      (ihom (gammaUnder.{u}.obj (op k))).map
        (𝒱.map (toZero ((dropFunctor (n + 1) m).obj K)).op) ▷ NDelta.{u} n) =
      (algAmbient n).map (deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
        (algAmbient n).map ((ihom (gammaUnder.{u}.obj (op k))).map
          (𝒱.map ((dropFunctor (n + 1) m).map (toZero K)).op) ▷ NDelta.{u} n) := by
    rw [hd, Functor.map_comp]
    rfl
  have h4 := congrArg (fun ψ => (ψ.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) w₀) h3
  refine Eq.trans ?_ (congrArg _ h4.symm)
  have h2 := congrArg (fun ψ => ψ.app (op ⦋0⦌) ((((algAmbient n).map
    (deltaPower (π.app (op (zeroIndex m))) n k).ι).app (op (zeroIndex (n + 1)))).app _ w₀))
    (rowsAmbient_obj_map 𝒱 n k (toZero K))
  exact (congrArg ((((rowsAmbient 𝒱 n).obj k).map (toZero K).op).app (op ⦋0⦌)) hy₀).trans h2

/-- If the rows `π` present `S`, every cell of `S` of a shape `K` whose first entry is `0` is
joined by a path to a degenerate one: on connected components, the degeneracy map from the
level `(0, …, 0)` of every value of `S` to the level `K` is surjective.  So the objects of
every row are the objects of `S`. -/
theorem surjective_mapπ₀_map_toZero_of_isRowPresentation
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)} (h : IsRowPresentation π S)
    (k : SegalGamma) (K : Fin (1 + m) → SimplexCategory)
    (hK : (takeFunctor (0 + 1) m).obj K = zeroIndex (0 + 1)) :
    Function.Surjective (SSet.mapπ₀ ((S.obj k).map (toZero K).op)) := by
  obtain ⟨-, Y, B, i, j, hY, hw⟩ := h
  intro c
  have hi := (hw k (op K)).1.bijective_mapπ₀
  have hj := (hw k (op K)).2.bijective_mapπ₀
  have hi₀ := (hw k (op (zeroIndex (0 + 1 + m)))).1.bijective_mapπ₀
  obtain ⟨d, hd⟩ := hj.2 (SSet.mapπ₀ ((i.app k).app (op K)) c)
  induction d using SSet.π₀.rec with | _ y =>
  obtain ⟨y₀, rfl⟩ := exists_map_toZero_of_isAlgRows hY k K hK y
  obtain ⟨c₀, hc₀⟩ := hi₀.2
    (SSet.mapπ₀ ((j.app k).app (op (zeroIndex (0 + 1 + m)))) (SSet.π₀.mk y₀))
  refine ⟨c₀, hi.1 ?_⟩
  rw [← hd, ← SSet.mapπ₀_comp_apply, (i.app k).naturality, SSet.mapπ₀_comp_apply, hc₀,
    ← SSet.mapπ₀_comp_apply, ← (j.app k).naturality, SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk]

end HigherCat
