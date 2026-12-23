import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineFinal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeExtension
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension

/-!
# Final objects over an edge from initial triples and base change

Let `v : K ⟶ S` and `z : Z ⟶ K` be left fibrations and suppose the triples at every point of `K`
have a strongly initial vertex.  Along an edge `σ` of `K` the two initial triples span a pushout
square in `S`.  So if `q` has Cartesian edges and, over pushout squares of `S`, a square with
coCartesian sides takes Cartesian edges to Cartesian edges, then the object that is final at the
start of `σ` is final at its end too: pushforwards are pointwise, by base change.

## Main results

* `InfinityCat.LocalComma.exists_isStronglyFinal_point`: final objects at the points.
* `InfinityCat.LocalComma.exists_isPointwiseFinal_edge`: pointwise final objects over the edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.LocalComma

open MarkedPair

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- The horn over the start of the interval is constant. -/
theorem horn_one_zero_ι : (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι =
    stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [comp_const]
  refine hom_ext_interval fun x => ?_
  obtain ⟨y, hy⟩ := x
  refine Eq.trans ?_ (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm 0) _).symm
  change y = _
  obtain ⟨j, hj, hy⟩ := (mem_horn_iff_notMem_range y 0).1 hy
  obtain rfl : j = 1 := (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) j hj
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change y i = 0
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (y i) with h | h
  · exact h
  · exact absurd ⟨i, h⟩ hy

/-- The start of the interval, in the horn. -/
theorem start_mem_horn :
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ∈
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨1, by decide, fun ⟨i, hi⟩ => by
    change (0 : Fin 2) = 1 at hi
    exact absurd hi (by decide)⟩

variable [Quasicategory S] [Quasicategory K]

/-- **Objects over an edge extend objects at its start.** -/
theorem exists_map_start_eq (hq : IsCoCartesianFibration q) (σ : (Δ[1] : SSet.{u}) ⟶ K)
    (w₀ : (comma q v z d (intervalStart ≫ σ)) _⦋0⦌) :
    ∃ w : (comma q v z d σ) _⦋0⦌, (map q v z d intervalStart rfl).app _ w = w₀ := by
  let H : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  let j : (H : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let k : (Δ[0] : SSet.{u}) ⟶ H :=
    SSet.const (X := (Δ[0] : SSet.{u})) (⟨_, start_mem_horn⟩ : (H : SSet.{u}) _⦋0⦌)
  have hj : j ≫ intervalStart ≫ σ = H.ι ≫ σ := by
    rw [← Category.assoc, ← horn_one_zero_ι]
  have hk : k ≫ H.ι = intervalStart := const_comp _ _
  have hkσ : k ≫ H.ι ≫ σ = intervalStart ≫ σ := by rw [← Category.assoc, hk]
  have := (trivialFibrations_map_horn (q := q) (v := v) (z := z) (d := d) hq (0 : Fin 2)
    Fin.last_pos (σ := σ) (σ' := H.ι ≫ σ) rfl) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  let b : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ comma q v z d σ :=
    { app := fun m => TypeCat.ofHom fun y => y.2.elim
      naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun y => y.2.elim }
  have sq : CommSq b (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (map q v z d H.ι (σ' := H.ι ≫ σ) rfl)
      (SSet.yonedaEquiv.symm ((map q v z d j hj).app _ w₀)) :=
    ⟨SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => y.2.elim⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← map_comp k H.ι hkσ rfl rfl hk, NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp sq.lift,
    sq.fac_right, Equiv.apply_symm_apply, ← NatTrans.comp_app_apply,
    map_comp k j hkσ hj (Category.id_comp _) (stdSimplex.isTerminalObj₀.hom_ext _ _),
    map_eq_id _ _ rfl, NatTrans.id_app]
  rfl

omit [Quasicategory S] [Quasicategory K] in
/-- The edges of a composite triangle over the interval at its ends. -/
theorem longEdge_whiskerRight (k : Fin 2) (T : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ X) :
    longEdge ((SSet.const (stdSimplex.obj₀Equiv.symm k) : Δ[0] ⟶ Δ[1]) ▷ Δ[2] ≫ T) =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫
        (Δ[1] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ T) := by
  rw [longEdge, lift_whiskerLeft_assoc, lift_whiskerRight_assoc, lift_whiskerLeft_assoc,
    comp_const]

omit [Quasicategory S] [Quasicategory K] in
/-- **The sides of a composite triangle over an edge of triples are coCartesian.** -/
theorem IsCompositeTriangle.isCoCartesianEdge_sides {σ : (Δ[1] : SSet.{u}) ⟶ K}
    {w : (comma q v z d σ) _⦋0⦌} {e : (Δ[1] : SSet.{u}) ⟶ arrowTriples σ z}
    {T : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ X} (hT : IsCompositeTriangle w e T)
    (hept : e ≫ triplePoint σ z = 𝟙 _) (t : Fin 2) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫
      (Δ[1] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ T)) := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) t
  · rw [show lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = ι₀
      from rfl, ← reassoc_of% (ι₀_whiskerLeft_δ_two (Δ[1] : SSet.{u})), hT.first,
      ι₀_comp_assoc, ι₀_growTriples_assoc, reassoc_of% hept, SSet.yonedaEquiv_comp]
    exact isCoCartesianEdge_sectionValue _ _
  · rw [show lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = ι₁
      from rfl, hT.ι₁_long, SSet.yonedaEquiv_comp]
    have h := isCoCartesianEdge_sectionFamily (q := q) (g := fst Z Δ[0] ≫ z ≫ v)
      (t := stdSimplex.obj₀Equiv.symm 0) (SSet.yonedaEquiv (e ≫ tripleEnd σ z)) d
    refine (congrArg (IsCoCartesianEdge q) ?_).mp h
    refine congrArg ((sectionFamily q _ _).app _) (Prod.ext rfl ?_)
    exact congrArg (fun f => (sectionsOver q (z ≫ v)).map f d)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

variable (d)

/-- **Final objects exist at the points** with initial triples, given Cartesian edges. -/
theorem exists_isStronglyFinal_point (hq : IsCoCartesianFibration q)
    (hlift : ∀ (e : S _⦋1⦌) (x : X _⦋0⦌), q.app _ x = S.δ 0 e →
      ∃ g : X _⦋1⦌, q.app _ g = e ∧ X.δ 0 g = x ∧ SSet.IsCartesianEdge q g)
    {y : (Δ[0] : SSet.{u}) ⟶ K} {c : (arrowTriples y z) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ (w : (comma q v z d y) _⦋0⦌) (T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X),
      IsCompositeTriangle w (SSet.yonedaEquiv.symm c) T ∧
        SSet.IsCartesianEdge q (longEdge T) ∧ IsStronglyFinal w := by
  obtain ⟨g, hgq, hg₀, hg⟩ := hlift (SSet.yonedaEquiv (arrowEdgeAt (SSet.yonedaEquiv.symm c) v))
    (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm c ≫ tripleEnd y z) (SSet.const d) ≫
      sectionFamily q _ _)) (by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst,
      Category.assoc, ← triple_comp, SSet.yonedaEquiv_const,
      ← SSet.yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply])
  exact exists_isStronglyFinal_of_isCartesianEdge hq _ hc.leftAnodyne g hgq hg₀ hg

variable {d}

omit [Quasicategory S] [Quasicategory K] in
/-- The ends of an edge of triples. -/
theorem const_comp_edge {σ : (Δ[1] : SSet.{u}) ⟶ K} {y : (Δ[0] : SSet.{u}) ⟶ K} {k : Fin 2}
    (hy : (SSet.const (stdSimplex.obj₀Equiv.symm k) : Δ[0] ⟶ Δ[1]) ≫ σ = y)
    {c : (arrowTriples y z) _⦋0⦌} {e : (Δ[1] : SSet.{u}) ⟶ arrowTriples σ z}
    (he : e.app _ (stdSimplex.obj₀Equiv.symm k) = (arrowTriplesMap _ hy z).app _ c) :
    (SSet.const (stdSimplex.obj₀Equiv.symm k) : Δ[0] ⟶ Δ[1]) ≫ e =
      SSet.yonedaEquiv.symm c ≫ arrowTriplesMap _ hy z := by
  rw [const_comp, he, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]

/-- **A pointwise final object over an edge exists** if the triples at its ends have initial
vertices and squares over pushout squares with coCartesian sides preserve Cartesian edges. -/
theorem exists_isPointwiseFinal_edge (hq : IsCoCartesianFibration q) (hv : leftFibrations v)
    (hz : leftFibrations z)
    (hlift : ∀ (e : S _⦋1⦌) (x : X _⦋0⦌), q.app _ x = S.δ 0 e →
      ∃ g : X _⦋1⦌, q.app _ g = e ∧ X.δ 0 g = x ∧ SSet.IsCartesianEdge q g)
    (hsq : ∀ zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ q))
        ((unitSquareTriangle 1 0).map (zz ≫ q)) →
      (∀ t : Fin 2, IsCoCartesianEdge q (SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz))) →
      SSet.IsCartesianEdge q (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz)) →
      SSet.IsCartesianEdge q (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)))
    (hinit : ∀ y : (Δ[0] : SSet.{u}) ⟶ K, ∃ c : (arrowTriples y z) _⦋0⦌, IsStronglyInitial c)
    (σ : (Δ[1] : SSet.{u}) ⟶ K) :
    ∃ u : (comma q v z d σ) _⦋0⦌, IsPointwiseFinal u := by
  have := hq.1
  let i₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨c, hc⟩ := hinit (intervalStart ≫ σ)
  obtain ⟨c', hc'⟩ := hinit (i₁ ≫ σ)
  obtain ⟨w₀, T₀, hT₀, hcart₀, hw₀⟩ := exists_isStronglyFinal_point d hq hlift hc
  obtain ⟨w, rfl⟩ := exists_map_start_eq hq σ w₀
  obtain ⟨e, he₀, he₁, hept⟩ := exists_edge_over_interval hz rfl (rfl : i₁ ≫ σ = _) hc c'
  -- the composite triangles over the edge
  let H : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  let j : (H : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hHe : H.ι ≫ e = j ≫ SSet.yonedaEquiv.symm c ≫ edgeStart z σ := by
    rw [horn_one_zero_ι, Category.assoc, const_comp_edge rfl he₀]
  have hTH := ((IsCompositeTriangle.map_iff _ _).1 hT₀).comp j
  rw [← hHe] at hTH
  obtain ⟨T, hTP, hT⟩ := exists_isCompositeTriangle w e H hTH
  have hstart : intervalStart ▷ Δ[2] ≫ T = T₀ := by
    let k : (Δ[0] : SSet.{u}) ⟶ H :=
      SSet.const (X := (Δ[0] : SSet.{u})) (⟨_, start_mem_horn⟩ : (H : SSet.{u}) _⦋0⦌)
    rw [← show k ≫ H.ι = intervalStart from const_comp _ _, comp_whiskerRight_assoc,
      hTP, ← comp_whiskerRight_assoc, stdSimplex.isTerminalObj₀.hom_ext (k ≫ j) (𝟙 _),
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  -- the square on their long sides
  let zz := (Δ[1] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ T
  have hzq : zz ≫ q = e ▷ Δ[1] ≫ toHomotopy (tripleArrow σ z) ≫ v := hT.long_comp
  have hx₀ := isStronglyInitial_edgeStart z σ hz _ hc.leftAnodyne
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hx₀
  have hpush : IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ q))
      ((unitSquareTriangle 1 0).map (zz ≫ q)) := by
    rw [hzq]
    exact isPushoutSquare_toHomotopy_of_initial_triples hv hz rfl hx₀ hc' e he₀ he₁ hept
  have h₁ := hsq zz hpush (hT.isCoCartesianEdge_sides hept)
    (by rw [← longEdge_whiskerRight, hstart]; exact hcart₀)
  -- finality at the end
  have hT₁ : IsCompositeTriangle ((map q v z d i₁ rfl).app _ w) (SSet.yonedaEquiv.symm c')
      (i₁ ▷ Δ[2] ≫ T) := by
    rw [IsCompositeTriangle.map_iff, ← const_comp_edge rfl he₁]
    exact hT.comp i₁
  have hw₁ := isStronglyFinal_of_isCartesianEdge hq _ hc'.leftAnodyne _ hT₁
    (by rw [longEdge_whiskerRight]; exact h₁)
  refine ⟨w, fun x σx hx => ?_⟩
  obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  subst hx
  simp only [SSet.yonedaEquiv_symm_zero]
  obtain rfl | rfl : t = 0 ∨ t = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) t
  · exact hw₀
  · exact hw₁

end InfinityCat.LocalComma
