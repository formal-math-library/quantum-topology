import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.Links3.InfinityCat.RelativeNerveEdge
import Canon.Lemmas.FurtherNotions.RanFactorisation.DiagramOverBase
import Canon.Published3.InfinityCat.RelativeNerve

/-!
# CoCartesian edges of relative nerves over a base

Let `F` be a diagram on `I` of simplicial sets over `S`.  Its relative nerve lies over `N(I) × S`.
If the maps of `F` preserve coCartesian edges, then an edge of the relative nerve is coCartesian
over `N(I) × S` exactly when its last value is coCartesian over `S`.  If moreover the values are
coCartesian fibrations over `S`, then the relative nerve is one over `N(I) × S`.

## Main definitions and results

* `InfinityCat.RelativeNerve.overProj ε`: the projection to `N(I) × S`.
* `InfinityCat.RelativeNerve.isCoCartesianEdge_overProj_iff`: its coCartesian edges.
* `InfinityCat.RelativeNerve.isCoCartesianFibration_overProj`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Monadicity FurtherNotions

namespace InfinityCat.RelativeNerve

open Export (RelativeNerveSimplex relativeNerve)
open Published3 (RelativeNerveEdge.mk RelativeNerveEdge.eq_mk RelativeNerveEdge.family_id_mk
  RelativeNerveEdge.family_δ_one_mk)

noncomputable section

/-! ### The vertex `0` of a horn -/

section Horn

variable (n : ℕ)

/-- The order map that sends only the first vertex to the first vertex. -/
def collapseTailHom : ⦋n + 2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => if i = 0 then 0 else 1, fun i j h => by
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · exact zero_le_one
      · exact absurd (le_antisymm (hj ▸ h) (Fin.zero_le _)) hi
      · exact le_rfl⟩

/-- The map of a horn to an edge that sends only the first vertex to the first vertex. -/
abbrev collapseTail : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1] :=
  Λ[n + 2, 0].ι ≫ SSet.stdSimplex.map (collapseTailHom n)

/-- The initial edge of the horn goes to the edge. -/
theorem collapseTail_hornInitialEdge :
    (collapseTail.{u} n).app _ (hornInitialEdge n) = topSimplex ⦋1⦌ := by
  refine stdSimplex.objEquiv.injective ?_
  ext i
  fin_cases i <;> rfl

/-- The simplices of the horn over the first vertex. -/
abbrev hornStart : (Λ[n + 2, 0] : SSet.{u}).Subcomplex :=
  fibre (collapseTail n) (stdSimplex.obj₀Equiv.symm 0)

variable {n}

/-- The other simplices of the horn end over the second vertex. -/
theorem collapseTail_last {k : SimplexCategory} (a : (Λ[n + 2, 0] : SSet.{u}).obj (op k))
    (ha : a ∉ (hornStart n).obj (op k)) :
    (stdSimplex.objEquiv ((collapseTail n).app (op k) a)).toOrderHom (Fin.last k.len) =
      Fin.last 1 := by
  by_contra h
  refine ha ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const k ⦋0⦌ 0, ?_⟩)
  refine stdSimplex.objEquiv.injective ?_
  ext i
  let f := (stdSimplex.objEquiv ((collapseTail n).app (op k) a)).toOrderHom
  have h0 : f (Fin.last k.len) = 0 := by_contra fun e => h (Fin.eq_one_of_ne_zero _ e)
  exact (congrArg Fin.val (Fin.le_zero_iff.1 ((f.monotone (Fin.le_last i)).trans_eq h0))).symm

/-- The simplices of the horn over the first vertex are the vertex `0`. -/
theorem hornStart_ι_comp {X : SSet.{u}} (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) :
    (hornStart n).ι ≫ σ = SSet.const (X.δ 1 (σ.app _ (hornInitialEdge n))) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
  have ha : a.1 = (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const k.unop ⦋0⦌ 0).op
      ((Λ[n + 2, 0] : SSet.{u}).δ 1 (hornInitialEdge n)) := by
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2
    refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
    ext i
    have hi := congrArg
      (fun t : (Δ[1] : SSet.{u}).obj k => (stdSimplex.objEquiv t).toOrderHom i) hφ
    have h0 : (stdSimplex.objEquiv a.1.1).toOrderHom i = 0 :=
      by_contra fun h => zero_ne_one (α := Fin 2) (hi.trans (if_neg h))
    exact (congrArg Fin.val h0).trans rfl
  refine (congrArg (σ.app k) ha).trans ?_
  rw [NatTrans.naturality_apply, δ_naturality_apply]
  rfl

/-- The vertex `0` is over the first vertex. -/
theorem δ_one_hornInitialEdge_mem :
    (Λ[n + 2, 0] : SSet.{u}).δ 1 (hornInitialEdge n) ∈ (hornStart n).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply _ 1 _).trans
    ((congrArg ((Δ[1] : SSet.{u}).δ 1) (collapseTail_hornInitialEdge n)).trans
      (stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))))

end Horn

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S : SSet.{u}}

/-- At the edge itself the value pushed to the last object is the last component. -/
theorem pushLast_topSimplex (b : (Δ[1] : SSet.{u}) ⟶ nerve I) {K : SSet.{u}} (q : K ⟶ Δ[1])
    (σ : K ⟶ relativeNerve F) (h : σ ≫ Export.relativeNerve.proj F = q ≫ b) (a : K _⦋1⦌)
    (ha : q.app _ a = topSimplex ⦋1⦌) :
    (pushLast b q σ h).app _ a ≍ (simplexAt σ a).family ⦋1⦌ (𝟙 _) := by
  refine (heq_of_eq (pushLast_app b q σ h _ a)).trans ?_
  rw [toLast_eq_eqToHom b (q.app _ a) (by rw [ha]; rfl) (congrArg (lastObj b) ha)]
  exact (map_eqToHom_heq F _ _).trans (map_eqToHom_heq F _ _)

/-- Every edge of a relative nerve is given by a vertex and an edge that starts at its image. -/
theorem exists_eq_edge_mk (s : RelativeNerveSimplex F ⦋1⦌) :
    ∃ (i j : I) (g : i ⟶ j) (x : (F.obj i) _⦋0⦌) (v : (F.obj j) _⦋1⦌)
      (h : (F.obj j).δ 1 v = (F.map g).app _ x), s = RelativeNerveEdge.mk g x v h := by
  obtain ⟨c, f, hf⟩ := s
  obtain ⟨i, j, g, rfl⟩ := ComposableArrows.mk₁_surjective c
  exact ⟨i, j, g, f ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 1), f ⦋1⦌ (𝟙 _),
    (hf ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) (𝟙 _)).symm,
    RelativeNerveEdge.eq_mk _ rfl HEq.rfl HEq.rfl⟩

/-- A vertex over an object is an included value. -/
theorem exists_valueIncl_eq {i : I} (s : (relativeNerve F) _⦋0⦌)
    (h : (Export.relativeNerve.proj F).app _ s = objVertex i) :
    ∃ x : (F.obj i) _⦋0⦌, (valueIncl F i).app _ x = s := by
  obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (SSet.yonedaEquiv.symm s) (X := i) (by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, h, SSet.yonedaEquiv_const])
  exact ⟨SSet.yonedaEquiv v, by rw [← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply]⟩

/-! ### The projection and its coCartesian edges -/

variable (ε : F ⟶ (Functor.const I).obj S)

/-- The projection of the relative nerve of a diagram over `S` to `N(I) × S`. -/
abbrev overProj : relativeNerve F ⟶ nerve I ⊗ S :=
  lift (Export.relativeNerve.proj F) (relativeNerveDesc ε)

/-- If the edge given by a vertex and an edge `v` is coCartesian over `N(I) × S`, then `v` is
coCartesian over `S`. -/
theorem isCoCartesianEdge_of_mk {i j : I} {g : i ⟶ j} {x : (F.obj i) _⦋0⦌} {v : (F.obj j) _⦋1⦌}
    (h : (F.obj j).δ 1 v = (F.map g).app _ x)
    (he : IsCoCartesianEdge (overProj ε) (RelativeNerveEdge.mk g x v h)) :
    IsCoCartesianEdge (ε.app j) v := by
  intro m σ τ w hσ
  let b : (Δ[1] : SSet.{u}) ⟶ nerve I := SSet.yonedaEquiv.symm (homEdge g)
  have hB : (hornStart m).ι ≫ collapseTail.{u} m = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    fibre_ι_comp _ _
  have hx : ((SSet.const x : (hornStart m : SSet.{u}) ⟶ F.obj i) ≫ valueIncl F i) ≫
      Export.relativeNerve.proj F = ((hornStart m).ι ≫ collapseTail m) ≫ b := by
    rw [hB, Category.assoc, valueIncl_proj, SSet.comp_const, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have key : ∀ (q : (hornStart m : SSet.{u}) ⟶ Δ[1])
      (hq : q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (hx : ((SSet.const x : (hornStart m : SSet.{u}) ⟶ F.obj i) ≫ valueIncl F i) ≫
        Export.relativeNerve.proj F = q ≫ b),
      pushLast b q _ hx = SSet.const x ≫ F.map g := by
    rintro _ rfl hx
    exact pushEdge_zero g (SSet.const x) hx
  -- the horn with the vertex `0` replaced by `x`
  obtain ⟨σ', hσ', hσ'B, hσ'l⟩ := exists_extension_over_last b (collapseTail m)
    (fun k a ha => collapseTail_last a ha) _ hx σ (((hornStart_ι_comp σ).trans
      ((congrArg SSet.const ((congrArg ((F.obj j).δ 1) hσ).trans h)).trans
        (SSet.const_comp x (F.map g)).symm)).trans (key _ hB hx).symm)
  have hσ'e : σ'.app _ (hornInitialEdge m) = RelativeNerveEdge.mk g x v h := by
    refine RelativeNerveEdge.eq_mk h ?_ ?_ ?_
    · refine (simplexAt_chain σ' hσ' (hornInitialEdge m)).trans ?_
      refine (congrArg (b.app _) (collapseTail_hornInitialEdge m)).trans ?_
      exact (SSet.yonedaEquiv.apply_symm_apply (homEdge g) :)
    · have h1 : (relativeNerve F).δ 1 (σ'.app _ (hornInitialEdge m)) = (valueIncl F i).app _ x :=
        (δ_naturality_apply σ' 1 _).symm.trans ((ConcreteCategory.congr_hom
          (NatTrans.congr_app hσ'B (op ⦋0⦌)) ⟨_, δ_one_hornInitialEdge_mem⟩).trans
            (congrArg ((valueIncl F i).app _) (const_app_vertex x _)))
      refine (congr_arg_heq
        (fun t : RelativeNerveSimplex F ⦋0⦌ => t.family ⦋0⦌ (𝟙 _)) h1).trans ?_
      exact (map_eqToHom_heq F rfl _).trans (heq_of_eq ((F.obj i).map_id_apply _ x))
    · refine (pushLast_topSimplex b _ σ' hσ' _ (collapseTail_hornInitialEdge m)).symm.trans ?_
      rw [hσ'l]
      exact heq_of_eq hσ
  obtain ⟨L, hL, hLτ⟩ := he m σ' (lift (SSet.stdSimplex.map (collapseTailHom m) ≫ b) τ)
    (CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, hσ', Category.assoc, Category.assoc, lift_fst]) (by
      rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
      exact (pushLast_desc ε _ _ σ' hσ').symm.trans
        ((congrArg (· ≫ ε.app j) hσ'l).trans w))) hσ'e
  have hLb : L ≫ Export.relativeNerve.proj F = SSet.stdSimplex.map (collapseTailHom m) ≫ b := by
    rw [← lift_fst (Export.relativeNerve.proj F) (relativeNerveDesc ε), ← Category.assoc, hLτ,
      lift_fst]
  refine ⟨pushLast b _ L hLb, ?_, ?_⟩
  · rw [← hσ'l]
    subst hL
    rfl
  · refine (pushLast_desc ε b _ L hLb).trans ?_
    rw [← lift_snd (Export.relativeNerve.proj F) (relativeNerveDesc ε), ← Category.assoc, hLτ,
      lift_snd]

/-- The projection to `N(I) × S` is an inner fibration if the values are so over `S`. -/
theorem innerFibration_overProj (hε : ∀ i, InnerFibration (ε.app i)) :
    InnerFibration (overProj ε) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, hn⟩
  constructor
  intro σ τ sq
  have hb : σ ≫ Export.relativeNerve.proj F = Λ[_, i].ι ≫ τ ≫ fst _ _ := by
    rw [← Category.assoc, ← sq.w, Category.assoc, lift_fst]
  have hs : σ ≫ relativeNerveDesc ε = Λ[_, i].ι ≫ τ ≫ snd _ _ := by
    rw [← Category.assoc, ← sq.w, Category.assoc, lift_snd]
  have := (hε (lastObj (τ ≫ fst _ _) (topSimplex _))).mem _ (horn_ι_mem_innerHornInclusions h₀ hn)
  have sq' : CommSq (pushLast (τ ≫ fst _ _) _ σ hb) Λ[_, i].ι (ε.app _) (τ ≫ snd _ _) :=
    ⟨(pushLast_desc ε _ _ σ hb).trans hs⟩
  obtain ⟨L, hL, hLA, hLl⟩ := exists_extension_of_last (τ ≫ fst _ _) (last_mem_of_notMem_horn hn.ne)
    σ hb sq'.lift sq'.fac_left
  refine ⟨⟨⟨L, hLA, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, lift_fst, hL, Category.id_comp]
  · rw [Category.assoc, lift_snd, ← pushLast_desc ε _ _ L hL, hLl, sq'.fac_right]

variable (hF : ∀ {i j : I} (f : i ⟶ j) (e : (F.obj i) _⦋1⦌), IsCoCartesianEdge (ε.app i) e →
  IsCoCartesianEdge (ε.app j) ((F.map f).app _ e))
include hF

/-- **The coCartesian edges of a relative nerve over `N(I) × S`** are those whose last value is
coCartesian over `S`, if the maps of the diagram preserve coCartesian edges. -/
theorem isCoCartesianEdge_overProj_iff (e : (relativeNerve F) _⦋1⦌) :
    IsCoCartesianEdge (overProj ε) e ↔ IsCoCartesianEdge (ε.app _)
      (Published3.relativeNerve.lastValue (show RelativeNerveSimplex F ⦋1⦌ from e)) := by
  refine ⟨fun he => ?_, fun he m σ τ w hσe => ?_⟩
  · obtain ⟨i, j, g, x, v, h, rfl⟩ := exists_eq_edge_mk (show RelativeNerveSimplex F ⦋1⦌ from e)
    exact (congrArg (IsCoCartesianEdge (ε.app j))
      (RelativeNerveEdge.family_id_mk g x v h)).mpr (isCoCartesianEdge_of_mk ε h he)
  · have hb : σ ≫ Export.relativeNerve.proj F = Λ[_, 0].ι ≫ τ ≫ fst _ _ := by
      rw [← Category.assoc, ← w, Category.assoc, lift_fst]
    have hs : σ ≫ relativeNerveDesc ε = Λ[_, 0].ι ≫ τ ≫ snd _ _ := by
      rw [← Category.assoc, ← w, Category.assoc, lift_snd]
    obtain ⟨f, -, hf⟩ := pushLast_app_eq_lastValue (τ ≫ fst _ _) σ hb (hornInitialEdge m) hσe
    obtain ⟨l, hl, hlS⟩ := hF f _ he m (pushLast (τ ≫ fst _ _) _ σ hb) (τ ≫ snd _ _)
      ((pushLast_desc ε _ _ σ hb).trans hs) (hf.trans (congrArg ((F.map f).app _)
        (eq_of_heq (map_eqToHom_heq F rfl _))))
    obtain ⟨L, hL, hLA, hLl⟩ := exists_extension_of_last (τ ≫ fst _ _)
      (last_mem_of_notMem_horn (by simp [Fin.ext_iff])) σ hb l hl
    refine ⟨L, hLA, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, lift_fst, hL, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← pushLast_desc ε _ _ L hL, hLl, hlS]

/-- **The relative nerve is a coCartesian fibration over `N(I) × S`** if the values are coCartesian
fibrations over `S` and the maps of the diagram preserve coCartesian edges. -/
theorem isCoCartesianFibration_overProj (hε : ∀ i, IsCoCartesianFibration (ε.app i)) :
    IsCoCartesianFibration (overProj ε) := by
  refine ⟨innerFibration_overProj ε fun i => (hε i).1, fun x ⟨c, s⟩ hs => ?_⟩
  obtain ⟨i, j, g, rfl⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows I 1 from c)
  obtain ⟨z, rfl⟩ := exists_valueIncl_eq (i := i) x
    ((congrArg Prod.fst hs).symm.trans (ComposableArrows.ext₀ rfl))
  have hlast (z : (F.obj i) _⦋0⦌) : Published3.relativeNerve.lastValue
      (show RelativeNerveSimplex F ⦋0⦌ from (valueIncl F i).app _ z) = z :=
    (map_eqToHom_heq F rfl _).eq.trans ((F.obj i).map_id_apply _ z)
  obtain ⟨v, hv, hvs, hvc⟩ := (hε j).2 ((F.map g).app _ z) s
    ((congrArg Prod.snd hs).trans ((congrArg ((ε.app i).app _) (hlast z)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality g) _) z).symm))
  refine ⟨RelativeNerveEdge.mk g z v hv, ?_, Prod.ext rfl ?_, ?_⟩
  · obtain ⟨z', hz'⟩ := exists_valueIncl_eq (i := i)
      ((relativeNerve F).δ 1 (RelativeNerveEdge.mk g z v hv)) (ComposableArrows.ext₀ rfl)
    refine hz'.symm.trans (congrArg ((valueIncl F i).app _) (eq_of_heq ?_))
    exact (heq_of_eq (hlast z')).symm.trans
      ((congr_arg_heq (fun t : RelativeNerveSimplex F ⦋0⦌ => t.family ⦋0⦌ (𝟙 _)) hz').trans
        (heq_of_eq (RelativeNerveEdge.family_δ_one_mk g z v hv)))
  · exact (congrArg ((ε.app j).app _) (RelativeNerveEdge.family_id_mk g z v hv)).trans hvs
  · exact (isCoCartesianEdge_overProj_iff ε hF _).2 ((congrArg (IsCoCartesianEdge (ε.app j))
      (RelativeNerveEdge.family_id_mk g z v hv)).mpr hvc)

end

end InfinityCat.RelativeNerve
