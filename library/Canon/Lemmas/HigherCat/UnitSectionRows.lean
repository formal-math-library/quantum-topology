import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.AlgGammaTrivial
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.HigherCat.PointCompletion

/-!
# Rows with one object and no maps of algebras

Let `π` be rows with a natural section by coCartesian edges that induces sections of the powers
by coCartesian edges, the row at `(0, …, 0)` being isomorphic to the base, and suppose that in
every row a map is determined by its projection to the base and by its vertices.  Then in every power and every row the only
algebra is the one of the section and it has only identity maps, so the `Γ`-object of composite
algebras is the point, and so is the Morita `Γ`-object.

## Main results

* `HigherCat.rowAlg_eq_ofSimplex_of_section`
* `HigherCat.isAlgRows_const_point_of_section`
* `HigherCat.isMoritaRows_const_point_of_section`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- If a map to `V` is determined by its projection along `q` and by its vertices, so is a map
to a power of `q`. -/
theorem deltaPower_hom_ext_of_vertices {V : SSet.{u}} (q : V ⟶ NFin.{u})
    (hsep : ∀ {Z : SSet.{u}} (f g : Z ⟶ V), f ≫ q = g ≫ q →
      (∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) → f = g)
    {n : ℕ} {k : HigherCat.SegalGamma} {Z : SSet.{u}}
    {G G' : Z ⟶ (deltaPower q n k : SSet.{u})}
    (hp : G ≫ deltaPower.proj q n k = G' ≫ deltaPower.proj q n k)
    (hv : ∀ z : Z _⦋0⦌, G.app _ z = G'.app _ z) : G = G' := by
  rw [← cancel_mono (deltaPower q n k).ι]
  apply CartesianMonoidalCategory.hom_ext
  · apply MonoidalClosed.uncurry_injective
    refine hsep _ _ ?_ fun z => ?_
    · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right]
      refine congrArg MonoidalClosed.uncurry ?_
      simp only [Category.assoc, deltaPower_ι_fst_comp]
      rw [deltaPower.proj] at hp
      simpa only [Category.assoc] using
        congrArg (· ≫ MonoidalClosed.curry (gammaBase.{u} n k)) hp
    · rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
      refine congrArg (fun x => ((ihom.ev _).app V).app (op ⦋0⦌) (z.1, x)) ?_
      exact congrArg (((deltaPower q n k).ι ≫ fst _ _).app (op ⦋0⦌)) (hv z.2)
  · exact (Category.assoc _ _ _).trans (hp.trans (Category.assoc _ _ _).symm)

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {U : (Functor.const _).obj NFin.{u} ⟶ 𝒱}
  (hU : ∀ l, U.app l ≫ π.app l = 𝟙 NFin.{u})
  (hc : ∀ l e, IsCoCartesianEdge (π.app l) ((U.app l).app (op ⦋1⦌) e))

variable (U n) in
/-- The section of the simplicial set containing the power of a row. -/
noncomputable def rowSect (k : SegalGamma) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    NDelta.{u} n ⟶ (ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj l) ⊗ NDelta.{u} n :=
  deltaPower.sect.{u} n k ≫
    (ihom (gammaUnder.{u}.obj (op k))).map (U.app l) ▷ NDelta.{u} n

/-- The section of the power of a row. -/
noncomputable def rowSectLift (n : ℕ) (k : SegalGamma) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    NDelta.{u} n ⟶ (deltaPower (π.app l) n k : SSet.{u}) :=
  deltaPower.sectLift n k ≫ deltaPowerPush (hU l) (fun e _ => hc l e) n k

/-- The section of the power, followed by the inclusion. -/
@[reassoc]
theorem rowSectLift_ι (k : SegalGamma) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    rowSectLift hU hc n k l ≫ (deltaPower (π.app l) n k).ι = rowSect n U k l := by
  rw [rowSectLift, Category.assoc, deltaPowerPush_ι, deltaPower.sectLift_ι_assoc, rowSect]

/-- The section lies over the base. -/
theorem rowSectLift_proj (k : SegalGamma) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    rowSectLift hU hc n k l ≫ deltaPower.proj (π.app l) n k = 𝟙 _ := by
  rw [rowSectLift, Category.assoc, deltaPowerPush_proj, deltaPower.sectLift_proj]

/-- The sections are natural in the row. -/
theorem rowSect_map (k : SegalGamma) {l l' : (Fin m → SimplexCategory)ᵒᵖ} (f : l ⟶ l') :
    rowSect n U k l ≫ (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map f) ▷ NDelta.{u} n =
      rowSect n U k l' := by
  rw [rowSect, rowSect, Category.assoc, ← comp_whiskerRight, ← Functor.map_comp,
    ← U.naturality f]
  exact congrArg (fun φ => deltaPower.sect.{u} n k ≫ (ihom _).map φ ▷ _) (Category.id_comp _)

/-- The sections are natural in `⟨k⟩`. -/
theorem rowSect_pre {k k' : SegalGamma} (g : k ⟶ k') (l : (Fin m → SimplexCategory)ᵒᵖ) :
    rowSect n U k l ≫
        (MonoidalClosed.pre (gammaUnder.{u}.map g.op)).app (𝒱.obj l) ▷ NDelta.{u} n =
      rowSect n U k' l := by
  rw [rowSect, rowSect, Category.assoc, ← comp_whiskerRight,
    (MonoidalClosed.pre (gammaUnder.{u}.map g.op)).naturality (U.app l), comp_whiskerRight,
    ← Category.assoc]
  exact congrArg (· ≫ _) (deltaPower.sect_pre n g)

variable [hiso : IsIso (π.app (op (zeroIndex m)))]

/-- The row at `(0, …, 0)` being the base, so is its power. -/
theorem proj_rowSectLift_zero (k : SegalGamma) :
    deltaPower.proj (π.app (op (zeroIndex m))) n k ≫ rowSectLift hU hc n k (op (zeroIndex m)) =
      𝟙 _ := by
  have hπU : π.app (op (zeroIndex m)) ≫ U.app (op (zeroIndex m)) = 𝟙 _ := by
    rw [← cancel_mono (π.app (op (zeroIndex m))), Category.assoc, hU, Category.id_comp]
    exact Category.comp_id _
  have hc' : ∀ e, IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (𝟙 NFin.{u}) ((π.app (op (zeroIndex m))).app _ e) :=
    fun e _ => isCoCartesianEdge_of_isIso _ _
  have hp : deltaPower.proj (π.app (op (zeroIndex m))) n k =
      deltaPowerPush (Category.comp_id _) hc' n k ≫ deltaPower.proj (𝟙 NFin.{u}) n k :=
    (deltaPowerPush_proj _ _ n k).symm
  rw [hp, rowSectLift, Category.assoc, deltaPower.proj_sectLift_assoc,
    ← cancel_mono (deltaPower (π.app (op (zeroIndex m))) n k).ι, Category.assoc, deltaPowerPush_ι,
    deltaPowerPush_ι_assoc, ← comp_whiskerRight, ← Functor.map_comp]
  erw [hπU]
  rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id, Category.id_comp]

include hU hc in
/-- The power of the row at `(0, …, 0)` is the base. -/
theorem isIso_deltaPower_proj_zero (k : SegalGamma) :
    IsIso (deltaPower.proj (π.app (op (zeroIndex m))) n k) :=
  ⟨rowSectLift hU hc n k _, proj_rowSectLift_zero hU hc k, rowSectLift_proj hU hc k _⟩

variable (hπ : ∀ (n : ℕ) (k : SegalGamma) l (e : (NDelta.{u} n) _⦋1⦌),
    IsCoCartesianEdge (deltaPower.proj (π.app l) n k) ((rowSectLift hU hc n k l).app _ e))
  (hsep : ∀ (l : (Fin m → SimplexCategory)ᵒᵖ) {Z : SSet.{u}} (f g : Z ⟶ 𝒱.obj l),
    f ≫ π.app l = g ≫ π.app l → (∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) → f = g)

include hπ hsep in
/-- In every row the algebras of the section are the only simplices of algebras. -/
theorem rowAlg_eq_ofSimplex_of_section (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    rowAlg π n k I l = Subcomplex.ofSimplex
      (homVertexEquiv _ _ (NDelta.overProj.{u} I ≫ rowSectLift hU hc n k (op l))) := by
  let D₀ := deltaPower.proj (π.app (op (zeroIndex m))) n k
  have : IsIso D₀ := isIso_deltaPower_proj_zero hU hc k
  have hinv : inv D₀ = rowSectLift hU hc n k (op (zeroIndex m)) :=
    IsIso.inv_eq_of_hom_inv_id (proj_rowSectLift_zero hU hc k)
  let v := homVertexEquiv _ _ (NDelta.overProj.{u} I ≫ rowSectLift hU hc n k (op l))
  have hv : ((ihom (NDelta.over.{u} I)).map ((deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
        (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n)).app
          (op ⦋0⦌) (homVertexEquiv _ _ (NDelta.overProj.{u} I ≫ inv D₀)) =
      ((ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι).app (op ⦋0⦌) v := by
    refine (homVertexEquiv_comp _ _).symm.trans (Eq.trans ?_ (homVertexEquiv_comp _ _))
    refine congrArg (homVertexEquiv _ _) ?_
    rw [hinv, Category.assoc, Category.assoc, rowSectLift_ι_assoc, rowSectLift_ι, rowSect_map]
  have hmono : Mono ((ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι) :=
    mono_ihom_map _ _
  apply le_antisymm
  · intro Δ y hy
    induction Δ using Opposite.rec with | _ Δ => ?_
    let g := SSet.yonedaEquiv.symm y
    have hg : Subcomplex.range g ≤ rowAlg π n k I l := by
      rintro Δ' _ ⟨a, rfl⟩
      exact (rowAlg π n k I l).map _ hy
    have hπg : g ≫ (ihom (NDelta.over.{u} I)).map (deltaPower.proj (π.app (op l)) n k) =
        SSet.const (homVertexEquiv _ _ (NDelta.overProj I)) := by
      have hle := hg.trans (inf_le_left.trans inf_le_left)
      rw [← Subcomplex.lift_ι g hle, Category.assoc, fibre_ι_comp, comp_const]
    have hz : ∀ z, g.app (op ⦋0⦌) z = v := fun z => by
      obtain ⟨w, hw, hwz⟩ := ((vertex_mem_fullSubcomplex_iff _).1 (hg _ ⟨z, rfl⟩).2 :)
      obtain ⟨M, rfl⟩ := (homVertexEquiv _ _).surjective w
      have hM := ((homVertexEquiv_mem_compositeAlg_iff _ I M).1 hw).2.2.1.1
      obtain rfl : M = NDelta.overProj.{u} I ≫ inv D₀ := (IsIso.eq_comp_inv _).2 hM
      exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono _)
        (hwz.symm.trans hv)
    have hgc : g = SSet.const v := by
      apply MonoidalClosed.uncurry_injective
      refine deltaPower_hom_ext_of_vertices _ (hsep (op l)) ?_ fun w => ?_
      · have hc₂ : (SSet.const v : stdSimplex.{u}.obj Δ ⟶ _) ≫
            (ihom (NDelta.over.{u} I)).map (deltaPower.proj (π.app (op l)) n k) =
            SSet.const (homVertexEquiv _ _ (NDelta.overProj I)) := by
          refine (const_comp _ _).trans (congrArg SSet.const ?_)
          refine (homVertexEquiv_comp _ _).symm.trans (congrArg (homVertexEquiv _ _) ?_)
          rw [Category.assoc, rowSectLift_proj, Category.comp_id]
        rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
          hπg, hc₂]
      · rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
        let ev := (ihom.ev (NDelta.over.{u} I)).app (deltaPower (π.app (op l)) n k : SSet.{u})
        change ev.app (op ⦋0⦌) (w.1, g.app (op ⦋0⦌) w.2) =
          ev.app (op ⦋0⦌) (w.1, (SSet.const v : stdSimplex.{u}.obj Δ ⟶ _).app (op ⦋0⦌) w.2)
        rw [hz, const_app_vertex]
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    exact ((congrArg SSet.yonedaEquiv hgc).symm.trans
      (SSet.yonedaEquiv.apply_symm_apply y))
  · refine (Subcomplex.ofSimplex_le_iff _ _).2
      ⟨⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      refine (homVertexEquiv_comp _ _).symm.trans (congrArg (homVertexEquiv _ _) ?_)
      rw [Category.assoc, rowSectLift_proj, Category.comp_id]
    · change IsDeltaAlg _ _ ((homVertexEquiv _ _).symm _)
      rw [Equiv.symm_apply_apply]
      exact ⟨by rw [Category.assoc, rowSectLift_proj, Category.comp_id],
        fun e _ _ => hπ n k (op l) _⟩
    · exact ⟨_, (homVertexEquiv_mem_compositeAlg_iff _ I _).2
        (isComposite_overProj_comp_inv D₀ I), hv⟩

include hπ hsep in
/-- In every row there is one chain of maps between algebras: the constant one at the algebra
of the section. -/
theorem rowAlgLevel_eq_ofSimplex_of_section (k : SegalGamma) (l : Fin m → SimplexCategory)
    (K : Fin (n + 1) → SimplexCategory) :
    rowAlgLevel π n k ((initFunctor n).obj K) l (K (Fin.last n)) =
      Subcomplex.ofSimplex (sectVertex (rowSectLift hU hc n k (op l)) K) := by
  let I := (initFunctor n).obj K
  have heq := rowAlg_eq_ofSimplex_of_section hU hc hπ hsep k I l
  have hext : ∀ (X : SSet.{u}) (f g : X ⟶ (rowAlg π n k I l : SSet.{u})), f = g := fun X f g => by
    ext Δ x
    exact Subtype.ext (eq_of_mem_ofSimplex_vertex _ (heq.le Δ (f.app Δ x).2)
      (heq.le Δ (g.app Δ x).2))
  have ha : homVertexEquiv _ _ (NDelta.overProj.{u} I ≫ rowSectLift hU hc n k (op l)) ∈
      (rowAlg π n k I l).obj (op ⦋0⦌) := by
    rw [heq]
    exact Subcomplex.mem_ofSimplex_obj _
  have hz : homVertexEquiv (stdSimplex.{u}.obj (K (Fin.last n))) _
      (SSet.const (⟨_, ha⟩ : (rowAlg π n k I l : SSet.{u}) _⦋0⦌)) ∈
      (InfinityCat.core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (rowAlg π n k I l : SSet.{u}))).obj (op ⦋0⦌) :=
    vertex_mem_core _ _
  refine le_antisymm ?_ ((Subcomplex.ofSimplex_le_iff _ _).2 ⟨⟨_, hz⟩, rfl⟩)
  rintro Δ _ ⟨s, rfl⟩
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
  have hs : s = (InfinityCat.core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (rowAlg π n k I l : SSet.{u})) : SSet.{u}).map
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ⟨_, hz⟩ := by
    apply Subtype.ext
    apply yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    exact hext _ _ _
  rw [hs]
  rfl

include hU hc hπ hsep in
/-- The `Γ`-object of composite algebras in the rows is the constant one at the point. -/
theorem isAlgRows_const_point_of_section :
    IsAlgRows π n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) := by
  refine ⟨{ app := fun k =>
              { app := fun K => SSet.const (sectVertex
                  (rowSect n U k ((dropFunctor (n + 1) m).op.obj K))
                  ((takeFunctor (n + 1) m).obj K.unop))
                naturality := fun K K' f => ?_ }
            naturality := fun k k' g => ?_ }, fun k K => ⟨?_, ?_⟩⟩
  · refine (Category.id_comp _).trans (Eq.trans ?_ (const_comp _ _).symm)
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (congrArg
      ((((algAmbient n).obj _).map ((takeFunctor (n + 1) m).map f.unop).op).app (op ⦋0⦌))
      (algAmbient_map_sectVertex (rowSect n U k ((dropFunctor (n + 1) m).op.obj K))
        ((ihom (gammaUnder.{u}.obj (op k))).map
          (𝒱.map ((dropFunctor (n + 1) m).op.map f)) ▷ NDelta.{u} n) _).symm)
    rw [rowSect_map]
    exact (map_sectVertex _ _).symm
  · ext K : 2
    refine (Category.id_comp _).trans (Eq.trans ?_ (const_comp _ _).symm)
    exact congrArg SSet.const (((algAmbient_map_sectVertex _ _ _).trans
      (congrArg (fun σ => sectVertex σ _) (rowSect_pre g _))).symm)
  · exact stdSimplex.isTerminalObj₀.mono_from _
  · refine (range_const_eq_ofSimplex _).trans ?_
    refine Eq.trans ?_ (congrArg (fun S => Subcomplex.image S _)
      (rowAlgLevel_eq_ofSimplex_of_section hU hc hπ hsep k _ _)).symm
    refine ((Subcomplex.image_ofSimplex _ _).trans (congrArg Subcomplex.ofSimplex ?_)).symm
    exact (algAmbient_map_sectVertex _ _ _).trans
      (congrArg (fun σ => sectVertex σ _) (rowSectLift_ι hU hc k _))

include hU hc hπ hsep in
/-- The point is a Morita `Γ`-object of the rows. -/
theorem isMoritaRows_const_point_of_section :
    IsMoritaRows π n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  ⟨fun D r ⟨t, sq⟩ => by
      have : IsIso r := sq.isIso_snd_of_isIso
      exact hasGoodRelativeTensorProducts_of_isIso r,
    _, Functor.whiskerLeft _ (underlyingSegalCounit (n + 1 + m)),
    isAlgRows_const_point_of_section hU hc hπ hsep,
    fun _ => isCompletion_underlyingSegalCounit_const_point (n + 1 + m)⟩

end HigherCat
