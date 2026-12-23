import Canon.InfinityCat.PrR
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.PreservesLimitsOp
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackColimit
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp

/-!
# Maps into a pullback that preserve small limits and are accessible

In a pullback of cocomplete and complete infinity-categories along accessible maps preserving
small limits, one of which is an isofibration, limits and sufficiently filtered colimits are
computed in the factors.  So the two projections are accessible and preserve small limits, and a
map into the pullback does exactly when its two composites do (Lurie, *Higher topos theory*,
Lemmas 5.4.5.5 and 5.5.3.18).

## Main results

* `InfinityCat.preservesSmallLimits_iff_op`
* `InfinityCat.isRightMap_fst_and_snd_of_isPullback`
* `InfinityCat.isRightMap_iff_of_isPullback`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

attribute [local instance] SSet.opFunctor_isEquivalence

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- A map preserves small limits exactly when its opposite preserves colimits of small shapes. -/
theorem preservesSmallLimits_iff_op [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y} :
    PreservesSmallLimits.{w} F ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      PreservesColimitsOfShape K (opFunctor.map F) := by
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  have := SSet.JoyalHorn.quasicategory_op (S := Y)
  rw [← preservesSmallColimits_iff]
  refine ⟨preservesSmallColimits_opFunctor_map, fun h K hK p c hc => ?_⟩
  exact (mapsToLimit_iff_mapsToColimit_opposite F p c).2
    (h K.op (fun n => small_map opObjEquiv) _ _
      ((SSet.isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc))

/-- The opposite of a complete quasicategory has colimits of small shapes. -/
theorem HasSmallLimits.hasColimitsOfShape_op [Quasicategory X] (hX : HasSmallLimits.{w} X)
    (hK : ∀ n, Small.{w} (K.obj n)) : HasColimitsOfShape K X.op := by
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  refine hasColimitsOfShape_of_isCocomplete.{w} (fun K' hK' p' => ?_) hK
  obtain ⟨K, hK, p, h, hp⟩ : ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
      (h : K.op = K'), opFunctor.map p = eqToHom h ≫ p' :=
    ⟨K'.op, fun n => small_map opObjEquiv, LeftExactCone.unopMap p', LeftExactCone.op_op K',
      LeftExactCone.opFunctor_map_unopMap p'⟩
  subst h
  obtain rfl : opFunctor.map p = p' := by rw [hp, eqToHom_refl, Category.id_comp]
  obtain ⟨c, hc⟩ := hX K hK p
  exact ⟨_, (SSet.isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc⟩

/-- A map that carries one colimit cocone of a diagram to a colimit cocone carries all of them
to colimit cocones. -/
theorem IsColimitCocone.map_of_map [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}
    {h h' : K ⊗ Δ[1] ⟶ X} {x x' : X _⦋0⦌} (hh : IsColimitCocone h x)
    (hh' : IsColimitCocone h' x') (hp : ι₀ ≫ h = ι₀ ≫ h')
    (hF : IsColimitCocone (h' ≫ F) (F.app _ x')) : IsColimitCocone (h ≫ F) (F.app _ x) := by
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨hx', ⟨e⟩⟩ := hh'.exists_edge_coconeVertexOf hp hx
  have hi := (hh'.iff_isInvertibleEdge hx' hp hx e).1 hh
  have h₁ := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h' ≫ F) (F.app _ x')
    (Category.assoc _ _ _).symm (ι₁_comp_comp_eq_const F hx')).1 hF
  rw [← altSlice.postcomp_app_coconeVertexOf F h' x' rfl hx'] at h₁
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h ≫ F) (F.app _ x)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hp))
    (ι₁_comp_comp_eq_const F hx)).2 ?_
  rw [← altSlice.postcomp_app_coconeVertexOf F h x hp hx]
  exact h₁.of_invertible_forget (e.map (altSlice.postcomp F rfl))
    (isInvertibleEdge_of_edge_eq rfl (hi.map F))

variable {M C B P Z : SSet.{u}} [Quasicategory M] [Quasicategory C] [Quasicategory B]
  {f : M ⟶ B} {g : C ⟶ B} {a : P ⟶ M} {b : P ⟶ C}

/-- The projections of a pullback along an isofibration preserve the colimits that exist in the
factors and are preserved by the maps to the base. -/
theorem preservesColimitsOfShape_of_isPullback (hg : IsIsofibration g) (sq : IsPullback a b f g)
    (hM : HasColimitsOfShape K M) (hC : HasColimitsOfShape K C)
    (hf : PreservesColimitsOfShape K f) (hg' : PreservesColimitsOfShape K g) :
    PreservesColimitsOfShape K a ∧ PreservesColimitsOfShape K b := by
  have : Quasicategory P := (hg.of_isPullback sq.flip).1
  refine ⟨fun h x hh => ?_, fun h x hh => ?_⟩ <;>
  · obtain ⟨h₁, x₁, hp₁, hh₁⟩ := hM ((ι₀ ≫ h) ≫ a)
    obtain ⟨h₂, x₂, hp₂, hh₂⟩ := hC ((ι₀ ≫ h) ≫ b)
    obtain ⟨h', x', hp', hh', ha', ha₀', hb'⟩ := exists_isColimitCocone_pullback hg sq (ι₀ ≫ h) hp₁
      hh₁ (hf _ _ hh₁) hp₂ hh₂ (hg' _ _ hh₂)
    first
    | exact hh.map_of_map hh' hp'.symm (by rwa [ha', ha₀'])
    | exact hh.map_of_map hh' hp'.symm hb'

omit [Quasicategory M] [Quasicategory C] in
/-- A map to a pullback along an inner fibration preserves colimits that its two composites
preserve and that one map to the base preserves. -/
theorem preservesColimitsOfShape_of_comp [InnerFibration g] (sq : IsPullback a b f g) {z : Z ⟶ P}
    (ha : PreservesColimitsOfShape K (z ≫ a)) (hb : PreservesColimitsOfShape K (z ≫ b))
    (hg : PreservesColimitsOfShape K g) : PreservesColimitsOfShape K z := by
  intro h x hh
  have ha' := ha h x hh
  have hb' := hb h x hh
  rw [← Category.assoc] at ha' hb'
  exact IsColimitCocone.of_isPullback_innerFibration sq (ι₁_comp_comp_eq_const z hh.choose)
    ha' hb' (hg _ _ hb')

/-- A map is accessible exactly when it carries the colimit cylinders of small `κ`-filtered shapes
to colimit cylinders, for some regular `κ`. -/
theorem isAccessibleFunctor_iff [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y} :
    IsAccessibleFunctor.{w} F ↔ ∃ κ : Cardinal.{w}, κ.IsRegular ∧
      ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → SSet.IsCardinalFiltered.{w} κ K →
        PreservesColimitsOfShape K F := by
  refine exists_congr fun κ => and_congr_right fun _ => ⟨fun h K hK hF e x hh => ?_,
    fun h K hK p c hF hc => ?_⟩
  · obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ e) e x rfl hh.choose
    rw [← hc, ← hx] at hh ⊢
    exact (mapsToColimit_iff_isColimitCocone F c).1 (h K hK _ c hF hh.sset)
  · exact (mapsToColimit_iff_isColimitCocone F c).2 (h K hK hF _ _ (isColimitCocone_of_sset hc))

variable (hg : IsIsofibration g) (sq : IsPullback a b f g) (hM : HasSmallColimits.{w} M)
  (hM' : HasSmallLimits.{w} M) (hC : HasSmallColimits.{w} C) (hC' : HasSmallLimits.{w} C)
  (hf : IsRightMap.{w} f) (hg' : IsRightMap.{w} g)

include hg sq hM hM' hC hC' hf hg' in
/-- The projections of a pullback along accessible maps preserving small limits are accessible
and preserve small limits. -/
theorem isRightMap_fst_and_snd_of_isPullback : IsRightMap.{w} a ∧ IsRightMap.{w} b := by
  have : Quasicategory P := (hg.of_isPullback sq.flip).1
  obtain ⟨κ, hκ, hfa⟩ := isAccessibleFunctor_iff.1 hf.1
  obtain ⟨τ, hτ, hga⟩ := isAccessibleFunctor_iff.1 hg'.1
  have hμ : (max κ τ).IsRegular := by
    rcases le_total κ τ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hacc := fun K (hK : ∀ n, Small.{w} ((K : SSet.{u}).obj n))
      (hF : SSet.IsCardinalFiltered.{w} (max κ τ) K) =>
    preservesColimitsOfShape_of_isPullback hg sq (hasColimitsOfShape_of_isCocomplete hM hK)
      (hasColimitsOfShape_of_isCocomplete hC hK)
      (hfa K hK (isCardinalFiltered_of_le (le_max_left κ τ) hF))
      (hga K hK (isCardinalFiltered_of_le (le_max_right κ τ) hF))
  have := SSet.JoyalHorn.quasicategory_op (S := M)
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := B)
  have hlim := fun K (hK : ∀ n, Small.{w} ((K : SSet.{u}).obj n)) =>
    preservesColimitsOfShape_of_isPullback hg.op (sq.map opFunctor)
      (hM'.hasColimitsOfShape_op hK) (hC'.hasColimitsOfShape_op hK)
      (preservesSmallLimits_iff_op.1 hf.2 K hK) (preservesSmallLimits_iff_op.1 hg'.2 K hK)
  exact ⟨⟨isAccessibleFunctor_iff.2 ⟨_, hμ, fun K hK hF => (hacc K hK hF).1⟩,
      preservesSmallLimits_iff_op.2 fun K hK => (hlim K hK).1⟩,
    ⟨isAccessibleFunctor_iff.2 ⟨_, hμ, fun K hK hF => (hacc K hK hF).2⟩,
      preservesSmallLimits_iff_op.2 fun K hK => (hlim K hK).2⟩⟩

include hg sq hM hM' hC hC' hf hg' in
/-- **A map into a pullback along accessible maps preserving small limits is accessible and
preserves small limits exactly when its composites with the projections are.** -/
theorem isRightMap_iff_of_isPullback [Quasicategory Z] (z : Z ⟶ P) :
    IsRightMap.{w} z ↔ IsRightMap.{w} (z ≫ a) ∧ IsRightMap.{w} (z ≫ b) := by
  obtain ⟨ha, hb⟩ := isRightMap_fst_and_snd_of_isPullback hg sq hM hM' hC hC' hf hg'
  refine ⟨fun h => ⟨isRightMap_comp h ha, isRightMap_comp h hb⟩, fun ⟨hza, hzb⟩ => ?_⟩
  have := hg.2.2.1
  have : Quasicategory P := (hg.of_isPullback sq.flip).1
  obtain ⟨κ, hκ, hKa⟩ := isAccessibleFunctor_iff.1 hza.1
  obtain ⟨μ, hμ, hKb⟩ := isAccessibleFunctor_iff.1 hzb.1
  obtain ⟨τ, hτ, hga⟩ := isAccessibleFunctor_iff.1 hg'.1
  have hν : (max (max κ μ) τ).IsRegular := by
    rcases max_choice (max κ μ) τ with h | h <;> rw [h]
    · rcases max_choice κ μ with h' | h' <;> rw [h'] <;> assumption
    · exact hτ
  refine ⟨isAccessibleFunctor_iff.2 ⟨_, hν, fun K hK hF => preservesColimitsOfShape_of_comp sq
    (hKa K hK (isCardinalFiltered_of_le ((le_max_left κ μ).trans (le_max_left _ τ)) hF))
    (hKb K hK (isCardinalFiltered_of_le ((le_max_right κ μ).trans (le_max_left _ τ)) hF))
    (hga K hK (isCardinalFiltered_of_le (le_max_right _ τ) hF))⟩,
    preservesSmallLimits_iff_op.2 fun K hK => ?_⟩
  have := hg.op.2.2.1
  have := SSet.JoyalHorn.quasicategory_op (S := B)
  refine preservesColimitsOfShape_of_comp (sq.map opFunctor) ?_ ?_
    (preservesSmallLimits_iff_op.1 hg'.2 K hK) <;> rw [← Functor.map_comp]
  · exact preservesSmallLimits_iff_op.1 hza.2 K hK
  · exact preservesSmallLimits_iff_op.1 hzb.2 K hK

end InfinityCat
