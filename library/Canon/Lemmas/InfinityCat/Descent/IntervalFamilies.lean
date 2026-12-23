import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.Lemmas.InfinityCat.Descent.IntervalExtension
import Canon.Lemmas.InfinityCat.Descent.Reindexing
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Existence

/-!
# The functor of a representable left fibration

Let `q : E ⟶ A ⊗ K` be a left fibration.  A family on intervals over a simplex `σ` of `K` is a
map `u` to `A` from the reversed simplex and a map `f` to `E` from the intervals of the simplex,
over `u` at the left ends and `σ` at the right ends; `u` and `f` may depend on parameters `Z`, and
be prescribed on `Z₀`.  The families form a simplicial set over `K`, and a map into it is a map
`U : Kᵒᵖ ⊗ Z ⟶ A` with a map from the edgewise subdivision of `K` to `E` over it.  With initial
vertices in the fibres over the vertices of `K` this simplicial set has a section: the functor
`U` that the initial vertices make up (Lurie, *Higher algebra*, Section 5.2.1).

## Main definitions and results

* `InfinityCat.IntervalFamily`, `InfinityCat.intervalFamilies`.
* `InfinityCat.intervalFamilies.lowPart`, `InfinityCat.intervalFamilies.intervalPart`.
* `InfinityCat.intervalFamilies.exists_section_extending`,
  `InfinityCat.intervalFamilies.exists_section`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.Intervals

namespace InfinityCat

variable {A E K Z T T' : SSet.{u}}

/-- The left ends of intervals, in the reindexing along the reversal. -/
def leftEnds (T : SSet.{u}) :
    edgewiseSubdivision.obj T ⟶ (reindexing SimplexCategory.rev).obj T :=
  edgewiseSubdivision.toOp T

/-- The reversal of a simplex, on the reindexing along the reversal. -/
noncomputable def reversal (k : ℕ) :
    (reindexing SimplexCategory.rev).obj (Δ[k] : SSet.{u}) ≅ Δ[k] :=
  stdSimplexOpIso k

/-- The reversed left ends and the right ends of intervals, in `A ⊗ K`. -/
def intervalEnds (u : (reindexing SimplexCategory.rev).obj T ⊗ Z ⟶ A) (σ : T ⟶ K) :
    edgewiseSubdivision.obj T ⊗ Z ⟶ A ⊗ K :=
  lift (leftEnds T ▷ Z ≫ u) (fst _ Z ≫ edgewiseSubdivision.toSelf T ≫ σ)

theorem edgewise_map_leftEnds (g : T' ⟶ T) :
    edgewiseSubdivision.map g ≫ leftEnds T =
      leftEnds T' ≫ (reindexing SimplexCategory.rev).map g := by
  ext d x
  exact (NatTrans.naturality_apply g _ x).symm

theorem edgewise_map_toSelf (g : T' ⟶ T) :
    edgewiseSubdivision.map g ≫ edgewiseSubdivision.toSelf T =
      edgewiseSubdivision.toSelf T' ≫ g := by
  ext d x
  exact (NatTrans.naturality_apply g _ x).symm

theorem intervalEnds_natural (g : T' ⟶ T) (u : (reindexing SimplexCategory.rev).obj T ⊗ Z ⟶ A)
    (σ : T ⟶ K) :
    edgewiseSubdivision.map g ▷ Z ≫ intervalEnds u σ =
      intervalEnds ((reindexing SimplexCategory.rev).map g ▷ Z ≫ u) (g ≫ σ) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [intervalEnds, intervalEnds, Category.assoc, lift_fst, lift_fst, ← comp_whiskerRight_assoc,
      edgewise_map_leftEnds, comp_whiskerRight_assoc]
  · rw [intervalEnds, intervalEnds, Category.assoc, lift_snd, lift_snd, whiskerRight_fst_assoc,
      reassoc_of% (edgewise_map_toSelf g)]

theorem lowMap_opIso_inv (k : ℕ) :
    lowMap.{u} k ≫ (reversal k).inv = leftEnds (Δ[k] : SSet.{u}) := by
  ext ⟨⟨d⟩⟩ z
  refine opObjEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
  change (((low z i.rev).rev).rev : Fin (k + 1)) = _
  rw [Fin.rev_rev]
  exact congrArg (SSet.stdSimplex.asOrderHom _) (congrArg _ (Fin.rev_rev i))

variable (q : E ⟶ A ⊗ K) (Z₀ : Z.Subcomplex)
  (U₀ : (reindexing SimplexCategory.rev).obj K ⊗ (Z₀ : SSet.{u}) ⟶ A)
  (F₀ : edgewiseSubdivision.obj K ⊗ (Z₀ : SSet.{u}) ⟶ E)

/-- A family on the intervals of a simplex of `K`, with prescribed restriction to `Z₀`. -/
@[ext]
structure IntervalFamily (d : SimplexCategory) : Type u where
  /-- The simplex of `K`. -/
  base : SSet.stdSimplex.obj d ⟶ K
  /-- The map to `A` from the reversed simplex. -/
  low : (reindexing SimplexCategory.rev).obj (SSet.stdSimplex.obj d) ⊗ Z ⟶ A
  /-- The map to `E` from the intervals. -/
  interval : edgewiseSubdivision.obj (SSet.stdSimplex.obj d) ⊗ Z ⟶ E
  /-- It lies over the ends of the intervals. -/
  interval_comp : interval ≫ q = intervalEnds low base
  /-- The prescribed restriction of `low`. -/
  low_restrict : _ ◁ Z₀.ι ≫ low = (reindexing SimplexCategory.rev).map base ▷ _ ≫ U₀
  /-- The prescribed restriction of `interval`. -/
  interval_restrict : _ ◁ Z₀.ι ≫ interval = edgewiseSubdivision.map base ▷ _ ≫ F₀

variable {q Z₀ U₀ F₀}

/-- The restriction of a family along a simplicial operator. -/
def IntervalFamily.restrict {d e : SimplexCategory} (θ : e ⟶ d)
    (x : IntervalFamily q Z₀ U₀ F₀ d) : IntervalFamily q Z₀ U₀ F₀ e where
  base := SSet.stdSimplex.map θ ≫ x.base
  low := (reindexing SimplexCategory.rev).map (SSet.stdSimplex.map θ) ▷ Z ≫ x.low
  interval := edgewiseSubdivision.map (SSet.stdSimplex.map θ) ▷ Z ≫ x.interval
  interval_comp := by rw [Category.assoc, x.interval_comp, intervalEnds_natural]
  low_restrict := by
    rw [whisker_exchange_assoc, x.low_restrict, Functor.map_comp, comp_whiskerRight_assoc]
  interval_restrict := by
    rw [whisker_exchange_assoc, x.interval_restrict, Functor.map_comp, comp_whiskerRight_assoc]

variable (q Z₀ U₀ F₀)

/-- The simplicial set of families on intervals. -/
def intervalFamilies : SSet.{u} where
  obj d := IntervalFamily q Z₀ U₀ F₀ d.unop
  map θ := ↾fun x => x.restrict θ.unop
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => IntervalFamily.ext ?_ ?_ ?_
    · exact (congrArg (· ≫ x.base) (SSet.stdSimplex.map_id d.unop)).trans (Category.id_comp _)
    · refine (congrArg (fun t => (reindexing _).map t ▷ Z ≫ x.low)
        (SSet.stdSimplex.map_id d.unop)).trans ?_
      rw [CategoryTheory.Functor.map_id, id_whiskerRight]
      exact Category.id_comp _
    · refine (congrArg (fun t => edgewiseSubdivision.map t ▷ Z ≫ x.interval)
        (SSet.stdSimplex.map_id d.unop)).trans ?_
      rw [CategoryTheory.Functor.map_id, id_whiskerRight]
      exact Category.id_comp _
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun x => IntervalFamily.ext ?_ ?_ ?_
    · exact (congrArg (· ≫ x.base) (SSet.stdSimplex.map_comp ψ.unop φ.unop)).trans
        (Category.assoc _ _ _)
    · refine (congrArg (fun t => (reindexing _).map t ▷ Z ≫ x.low)
        (SSet.stdSimplex.map_comp ψ.unop φ.unop)).trans ?_
      rw [Functor.map_comp, comp_whiskerRight]
      exact Category.assoc _ _ _
    · refine (congrArg (fun t => edgewiseSubdivision.map t ▷ Z ≫ x.interval)
        (SSet.stdSimplex.map_comp ψ.unop φ.unop)).trans ?_
      rw [Functor.map_comp, comp_whiskerRight]
      exact Category.assoc _ _ _

namespace intervalFamilies

/-- The projection to `K`. -/
def proj : intervalFamilies q Z₀ U₀ F₀ ⟶ K where
  app d := ↾fun x => SSet.yonedaEquiv (n := d.unop) x.base
  naturality {d e} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => SSet.yonedaEquiv.symm.injective ?_
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.map θ.unop ≫ x.base)) =
      SSet.yonedaEquiv.symm (K.map θ.unop.op (SSet.yonedaEquiv x.base))
    rw [Equiv.symm_apply_apply]
    exact (congrArg (SSet.stdSimplex.map θ.unop ≫ ·) (Equiv.symm_apply_apply _ _).symm).trans
      (SSet.yonedaEquiv_symm_naturality_left _ _)

variable {q Z₀ U₀ F₀}

theorem base_eq {n : ℕ} (x : (intervalFamilies q Z₀ U₀ F₀) _⦋n⦌) :
    x.base = SSet.yonedaEquiv.symm ((proj q Z₀ U₀ F₀).app _ x) :=
  (Equiv.symm_apply_apply _ _).symm

variable (a : T ⟶ intervalFamilies q Z₀ U₀ F₀)

/-- The map to `A` of a map to the families. -/
def lowPart : (reindexing SimplexCategory.rev).obj T ⊗ Z ⟶ A :=
  reindexing.desc (fun d x => IntervalFamily.low (a.app (op d) x))
    fun _ _ θ x => congrArg IntervalFamily.low (NatTrans.naturality_apply a θ.op x)

/-- The map to `E` of a map to the families. -/
def intervalPart : edgewiseSubdivision.obj T ⊗ Z ⟶ E :=
  reindexing.desc (Q := SimplexCategory.edgewise)
    (fun d x => IntervalFamily.interval (a.app (op d) x))
    fun _ _ θ x => congrArg IntervalFamily.interval (NatTrans.naturality_apply a θ.op x)

theorem map_lowPart {n : ℕ} (x : T _⦋n⦌) :
    (reindexing SimplexCategory.rev).map (SSet.yonedaEquiv.symm x) ▷ Z ≫ lowPart a =
      IntervalFamily.low (a.app _ x) :=
  reindexing.map_yoneda_desc _ _ x

theorem map_intervalPart {n : ℕ} (x : T _⦋n⦌) :
    edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ Z ≫ intervalPart a =
      IntervalFamily.interval (a.app _ x) :=
  reindexing.map_yoneda_desc (Q := SimplexCategory.edgewise) _ _ x

theorem base_app {n : ℕ} (x : T _⦋n⦌) :
    IntervalFamily.base (a.app _ x) = SSet.yonedaEquiv.symm x ≫ a ≫ proj q Z₀ U₀ F₀ := by
  rw [base_eq, SSet.yonedaEquiv_symm_comp]
  rfl

theorem intervalPart_comp :
    intervalPart a ≫ q = intervalEnds (lowPart a) (a ≫ proj q Z₀ U₀ F₀) := by
  refine reindexing.hom_ext (Q := SimplexCategory.edgewise) fun n x => ?_
  change edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ Z ≫ _ =
    edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ Z ≫ _
  rw [reassoc_of% (map_intervalPart a x), intervalEnds_natural, map_lowPart, ← base_app]
  exact IntervalFamily.interval_comp _

theorem lowPart_restrict :
    _ ◁ Z₀.ι ≫ lowPart a =
      (reindexing SimplexCategory.rev).map (a ≫ proj q Z₀ U₀ F₀) ▷ _ ≫ U₀ := by
  refine reindexing.hom_ext fun n x => ?_
  rw [← whisker_exchange_assoc, map_lowPart, ← comp_whiskerRight_assoc, ← Functor.map_comp,
    ← base_app]
  exact IntervalFamily.low_restrict _

theorem intervalPart_restrict :
    _ ◁ Z₀.ι ≫ intervalPart a =
      edgewiseSubdivision.map (a ≫ proj q Z₀ U₀ F₀) ▷ _ ≫ F₀ := by
  refine reindexing.hom_ext (Q := SimplexCategory.edgewise) fun n x => ?_
  change edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _ =
    edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _
  rw [← whisker_exchange_assoc, map_intervalPart, ← comp_whiskerRight_assoc, ← Functor.map_comp,
    ← base_app]
  exact IntervalFamily.interval_restrict _

/-- The simplices of the subdivided boundary, as simplices of the subdivision of the boundary. -/
def ofSubdividedBoundary (k : ℕ) : (subdividedBoundary.{u} k : SSet.{u}) ⟶
    edgewiseSubdivision.obj (∂Δ[k] : SSet.{u}) where
  app d := ↾fun z => ⟨z.1, by
    obtain ⟨j, hj⟩ := z.2
    refine (mem_boundary_iff_notMem_range (d := (SimplexCategory.edgewise.obj d.unop).len) _).2
      ⟨j, fun ⟨p, hp⟩ => ?_⟩
    rcases SimplexCategory.exists_copy (m := d.unop) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (hj c).1 hp
    · exact (hj c).2 hp⟩
  naturality _ _ _ := rfl

/-- The simplices of the subdivision of the boundary, as simplices of the subdivided boundary. -/
def toSubdividedBoundary (k : ℕ) : edgewiseSubdivision.obj (∂Δ[k] : SSet.{u}) ⟶
    (subdividedBoundary.{u} k : SSet.{u}) :=
  Subcomplex.lift (edgewiseSubdivision.map ∂Δ[k].ι) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range
      (d := (SimplexCategory.edgewise.obj ⦋d⦌).len) _).1 hz
    exact ⟨j, fun i => ⟨fun h => hj ⟨_, h⟩, fun h => hj ⟨_, h⟩⟩⟩)

theorem toSubdividedBoundary_ofSubdividedBoundary (k : ℕ) :
    toSubdividedBoundary k ≫ ofSubdividedBoundary k = 𝟙 _ :=
  rfl

theorem toSubdividedBoundary_ι (k : ℕ) :
    toSubdividedBoundary.{u} k ≫ (subdividedBoundary k).ι = edgewiseSubdivision.map ∂Δ[k].ι :=
  rfl

theorem ofSubdividedBoundary_ι (k : ℕ) :
    ofSubdividedBoundary.{u} k ≫ edgewiseSubdivision.map ∂Δ[k].ι = (subdividedBoundary k).ι :=
  rfl

/-- The reversed boundary, as a part of the simplex. -/
noncomputable def toBoundary (k : ℕ) : (reindexing SimplexCategory.rev).obj (∂Δ[k] : SSet.{u}) ⟶
    (∂Δ[k] : SSet.{u}) :=
  Subcomplex.lift ((reindexing SimplexCategory.rev).map ∂Δ[k].ι ≫ (reversal k).hom) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hx
    exact (mem_boundary_iff_notMem_range _).2
      ⟨j.rev, fun ⟨i, hi⟩ => hj ⟨i.rev, Fin.rev_injective hi⟩⟩)

/-- The boundary, as a part of the reversed boundary. -/
noncomputable def boundaryReversal (k : ℕ) :
    (∂Δ[k] : SSet.{u}) ⟶ (reindexing SimplexCategory.rev).obj (∂Δ[k] : SSet.{u}) :=
  boundaryReverse (𝟙 _)

theorem boundaryReversal_map_ι (k : ℕ) :
    boundaryReversal k ≫ (reindexing SimplexCategory.rev).map ∂Δ[k].ι =
      ∂Δ[k].ι ≫ (reversal k).inv :=
  rfl

theorem toBoundary_boundaryReversal (k : ℕ) :
    toBoundary.{u} k ≫ boundaryReversal.{u} k = 𝟙 _ := by
  have : Mono ((reindexing SimplexCategory.rev).map (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => inferInstanceAs
      (Mono ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι.app _))
  rw [← cancel_mono ((reindexing SimplexCategory.rev).map (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι),
    Category.assoc, boundaryReversal_map_ι, toBoundary, Subcomplex.lift_ι_assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Category.id_comp]

/-- Families given on the boundary of a simplex extend over it, when the values at the intervals of
length zero at the last vertex are initial in their fibres over `K`. -/
theorem exists_filler (hq : leftFibrations q)
    (hF₀ : F₀ ≫ q = intervalEnds U₀ (𝟙 K)) {n : ℕ} (σ : Δ[n + 1] ⟶ K)
    (a : (∂Δ[n + 1] : SSet.{u}) ⟶ intervalFamilies q Z₀ U₀ F₀)
    (ha : a ≫ proj q Z₀ U₀ F₀ = ∂Δ[n + 1].ι ≫ σ)
    (hinit : ∀ (m : ℕ) (z : Z _⦋m⦌), z ∉ Z₀.obj (op ⦋m⦌) → ∀ w,
      IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)
        ((IntervalFamily.interval (a.app _ (boundaryVertex n (Fin.last (n + 1))))).app _
          (w, Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z))) :
    ∃ τ : Δ[n + 1] ⟶ intervalFamilies q Z₀ U₀ F₀,
      ∂Δ[n + 1].ι ≫ τ = a ∧ τ ≫ proj q Z₀ U₀ F₀ = σ := by
  let k := n + 1
  let bd : (Δ[k] : SSet.{u}).Subcomplex := ∂Δ[k]
  let opI := reversal.{u} k
  let uU : (bd.unionProd Z₀ : SSet.{u}) ⟶ A :=
    (Subcomplex.unionProd.isPushout bd Z₀).desc
      (opI.inv ▷ _ ≫ (reindexing SimplexCategory.rev).map σ ▷ _ ≫ U₀)
      (boundaryReversal.{u} k ▷ Z ≫ lowPart a) (by
        rw [whisker_exchange_assoc, lowPart_restrict, ha, Functor.map_comp,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (boundaryReversal _),
          boundaryReversal_map_ι, comp_whiskerRight_assoc])
  let fU : ((subdividedBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶ E :=
    (Subcomplex.unionProd.isPushout (subdividedBoundary.{u} k) Z₀).desc
      (edgewiseSubdivision.map σ ▷ _ ≫ F₀)
      (ofSubdividedBoundary k ▷ Z ≫ intervalPart a) (by
        rw [whisker_exchange_assoc, intervalPart_restrict, ha, Functor.map_comp,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (ofSubdividedBoundary _),
          ofSubdividedBoundary_ι])
  have huU₁ : Subcomplex.unionProd.ι₁ bd Z₀ ≫ uU =
      opI.inv ▷ _ ≫ (reindexing SimplexCategory.rev).map σ ▷ _ ≫ U₀ :=
    (Subcomplex.unionProd.isPushout bd Z₀).inl_desc _ _ _
  have huU₂ : Subcomplex.unionProd.ι₂ bd Z₀ ≫ uU =
      boundaryReversal.{u} k ▷ Z ≫ lowPart a :=
    (Subcomplex.unionProd.isPushout bd Z₀).inr_desc _ _ _
  have hfU₁ : Subcomplex.unionProd.ι₁ (subdividedBoundary.{u} k) Z₀ ≫ fU =
      edgewiseSubdivision.map σ ▷ _ ≫ F₀ :=
    (Subcomplex.unionProd.isPushout (subdividedBoundary.{u} k) Z₀).inl_desc _ _ _
  have hfU₂ : Subcomplex.unionProd.ι₂ (subdividedBoundary.{u} k) Z₀ ≫ fU =
      ofSubdividedBoundary k ▷ Z ≫ intervalPart a :=
    (Subcomplex.unionProd.isPushout (subdividedBoundary.{u} k) Z₀).inr_desc _ _ _
  have h₁ : fU ≫ q ≫ fst A K = lowGiven Z₀ k ≫ uU := by
    refine (Subcomplex.unionProd.isPushout _ _).hom_ext ?_ ?_
    · rw [reassoc_of% hfU₁, reassoc_of% hF₀, intervalEnds, lift_fst, ← comp_whiskerRight_assoc,
        edgewise_map_leftEnds, ← lowMap_opIso_inv, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        ← huU₁]
      rfl
    · rw [reassoc_of% hfU₂, reassoc_of% (intervalPart_comp a), intervalEnds, lift_fst]
      refine Eq.trans ?_ (Eq.trans (congrArg
        (Subcomplex.lift ((subdividedBoundary.{u} k).ι ≫ lowMap k) (by
          rintro ⟨⟨d⟩⟩ _ ⟨⟨z, hz⟩, rfl⟩
          exact lowMap_mem_boundary (subdividedBoundary_le_lowBoundary k _ hz)) ▷ Z ≫ ·)
        huU₂.symm) rfl)
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      refine congrArg (fun t => t ▷ Z ≫ lowPart a) ?_
      ext ⟨⟨d⟩⟩ ⟨z, hz⟩
      refine opObjEquiv.injective (Subtype.ext ?_)
      exact (congrArg opObjEquiv (ConcreteCategory.congr_hom
        (NatTrans.congr_app (lowMap_opIso_inv.{u} k) (op ⦋d⦌)) z)).symm
  have h₂ : fU ≫ q ≫ snd A K =
      Subcomplex.ι _ ≫ fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ σ := by
    refine (Subcomplex.unionProd.isPushout _ _).hom_ext ?_ ?_
    · rw [reassoc_of% hfU₁, reassoc_of% hF₀, intervalEnds, lift_snd, whiskerRight_fst_assoc,
        reassoc_of% (edgewise_map_toSelf σ), Category.comp_id]
      rfl
    · rw [reassoc_of% hfU₂, reassoc_of% (intervalPart_comp a), intervalEnds, lift_snd, ha,
        whiskerRight_fst_assoc, ← Category.assoc (edgewiseSubdivision.toSelf _),
        ← edgewise_map_toSelf, Category.assoc, reassoc_of% (ofSubdividedBoundary_ι.{u} k)]
      rfl
  obtain ⟨u, f, hu, hf, hfq⟩ := exists_family_extension Z₀ hq σ (Or.inl n.succ_pos) uU fU h₁ h₂
    fun m z hz h => by
      let pt : (edgewiseSubdivision.obj (Δ[0] : SSet.{u})) _⦋0⦌ := columnSimplex (k := 0)
        (SSet.stdSimplex.obj₀Equiv.symm 0)
      have hcor : (column k).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) ∈
          (subdividedBoundary.{u} k).obj (op ⦋0⦌) := column_zero_mem n.succ_pos
      have e₁ : fU.app _ ⟨_, h⟩ = (intervalPart a).app _
          ((ofSubdividedBoundary k).app _ ⟨_, hcor⟩,
            Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z) := by
        let w : ((subdividedBoundary.{u} k : SSet.{u}) ⊗ Z) _⦋0⦌ :=
          (⟨_, hcor⟩, Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z)
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hfU₂ (op ⦋0⦌)) w)
        exact congrArg (fU.app _) (Subtype.ext rfl)
      rw [e₁]
      have e₂ := hinit m z hz pt
      rw [← map_intervalPart a (boundaryVertex n (Fin.last (n + 1)))] at e₂
      convert e₂ using 1
      refine congrArg ((intervalPart a).app _) (Prod.ext ?_ rfl)
      refine Subtype.ext (SSet.stdSimplex.ext _ _ fun p => ?_)
      rcases SimplexCategory.exists_copy (m := ⦋0⦌) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact (low_columnSimplex (SSet.stdSimplex.obj₀Equiv.symm 0) c).trans (Fin.rev_zero _)
      · exact high_columnSimplex (SSet.stdSimplex.obj₀Equiv.symm 0) c
  have hu₁ : _ ◁ Z₀.ι ≫ u = Subcomplex.unionProd.ι₁ bd Z₀ ≫ uU := by
    rw [← hu, ← Category.assoc, Subcomplex.unionProd.ι₁_ι]
  have hf₁ : _ ◁ Z₀.ι ≫ f = Subcomplex.unionProd.ι₁ (subdividedBoundary.{u} k) Z₀ ≫ fU := by
    rw [← hf, ← Category.assoc, Subcomplex.unionProd.ι₁_ι]
  let x : IntervalFamily q Z₀ U₀ F₀ ⦋k⦌ :=
    { base := σ
      low := opI.hom ▷ Z ≫ u
      interval := f
      interval_comp := by
        rw [hfq, intervalEnds, ← lowMap_opIso_inv, ← comp_whiskerRight_assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      low_restrict := by
        rw [whisker_exchange_assoc, hu₁, huU₁, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
          id_whiskerRight, Category.id_comp]
      interval_restrict := hf₁.trans hfU₁ }
  let x' : (intervalFamilies q Z₀ U₀ F₀) _⦋n + 1⦌ := x
  refine ⟨SSet.yonedaEquiv.symm x', ?_, ?_⟩
  · have hlow : (reindexing SimplexCategory.rev).map bd.ι ▷ Z ≫ x.low = lowPart a := by
      rw [← comp_whiskerRight_assoc]
      have e : bd.ι ▷ Z ≫ u = boundaryReversal.{u} k ▷ Z ≫ lowPart a := by
        rw [← huU₂, ← hu, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]
      have e' := congrArg (toBoundary.{u} k ▷ Z ≫ ·) e
      simp only [← comp_whiskerRight_assoc, toBoundary_boundaryReversal, id_whiskerRight,
        Category.id_comp] at e'
      rw [← e', toBoundary, Subcomplex.lift_ι]
    have hint : edgewiseSubdivision.map bd.ι ▷ Z ≫ x.interval = intervalPart a := by
      have e : (subdividedBoundary k).ι ▷ Z ≫ f =
          ofSubdividedBoundary k ▷ Z ≫ intervalPart a := by
        rw [← hfU₂, ← hf, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]
      have e' := congrArg (toSubdividedBoundary.{u} k ▷ Z ≫ ·) e
      simp only [← comp_whiskerRight_assoc, toSubdividedBoundary_ofSubdividedBoundary,
        toSubdividedBoundary_ι, id_whiskerRight, Category.id_comp] at e'
      exact e'
    ext ⟨⟨d⟩⟩ y
    have hy : SSet.yonedaEquiv.symm y ≫ bd.ι =
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1) := by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_map,
        Equiv.symm_apply_apply]
      rfl
    have hmap : (SSet.yonedaEquiv.symm x').app _ y.1 =
        (intervalFamilies q Z₀ U₀ F₀).map (SSet.stdSimplex.objEquiv y.1).op x' := by
      conv_lhs => rw [← SSet.stdSimplex.objEquiv.symm_apply_apply y.1]
      exact yonedaEquiv_symm_app_objEquiv_symm x' _
    refine hmap.trans (IntervalFamily.ext ?_ ?_ ?_)
    · change SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1) ≫ σ =
        IntervalFamily.base (a.app _ y)
      rw [← hy, Category.assoc, ← ha, base_app]
    · change (reindexing SimplexCategory.rev).map
        (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)) ▷ Z ≫ x.low =
          IntervalFamily.low (a.app _ y)
      rw [← map_lowPart a y, ← hlow, ← hy, Functor.map_comp, comp_whiskerRight_assoc]
    · change edgewiseSubdivision.map (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)) ▷ Z ≫
        x.interval = IntervalFamily.interval (a.app _ y)
      rw [← map_intervalPart a y, ← hint, ← hy, Functor.map_comp, comp_whiskerRight_assoc]
  · rw [SSet.yonedaEquiv_symm_comp]
    exact (base_eq x').symm

/-- Families on a simplicial subset of `K` with all the vertices extend to a section, when they
are initial in their fibres at the new parameters. -/
theorem exists_section_extending (hq : leftFibrations q) (hF₀ : F₀ ≫ q = intervalEnds U₀ (𝟙 K))
    (L : K.Subcomplex) (hL : ∀ i : K _⦋0⦌, i ∈ L.obj (op ⦋0⦌))
    (g : (L : SSet.{u}) ⟶ intervalFamilies q Z₀ U₀ F₀) (hg : g ≫ proj q Z₀ U₀ F₀ = L.ι)
    (hinit : ∀ i (m : ℕ) (z : Z _⦋m⦌), z ∉ Z₀.obj (op ⦋m⦌) → ∀ w,
      IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)
        ((IntervalFamily.interval (g.app _ ⟨i, hL i⟩)).app _
          (w, Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z))) :
    ∃ s : K ⟶ intervalFamilies q Z₀ U₀ F₀, L.ι ≫ s = g ∧ s ≫ proj q Z₀ U₀ F₀ = 𝟙 K :=
  SSet.EdgeExtension.exists_lift_of_boundaries (proj q Z₀ U₀ F₀) hL g (𝟙 K)
    (hg.trans (Category.comp_id _).symm) fun n b _ _ a ha hvert => by
      obtain ⟨τ, hτ₁, hτ₂⟩ := exists_filler hq hF₀ (SSet.yonedaEquiv.symm b) a
        (by rw [ha, Category.comp_id]) fun m z hz w => by
          rw [hvert]
          exact hinit _ m z hz w
      exact ⟨τ, hτ₁, by rw [hτ₂, Category.comp_id]⟩

/-- With chosen families over the vertices of `K`, initial in their fibres at the new parameters,
the families have a section. -/
theorem exists_section (hq : leftFibrations q) (hF₀ : F₀ ≫ q = intervalEnds U₀ (𝟙 K))
    (V : K _⦋0⦌ → (intervalFamilies q Z₀ U₀ F₀) _⦋0⦌)
    (hV : ∀ i, (proj q Z₀ U₀ F₀).app _ (V i) = i)
    (hinit : ∀ i (m : ℕ) (z : Z _⦋m⦌), z ∉ Z₀.obj (op ⦋m⦌) → ∀ w,
      IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)
        ((IntervalFamily.interval (V i)).app _
          (w, Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z))) :
    ∃ s : K ⟶ intervalFamilies q Z₀ U₀ F₀, s ≫ proj q Z₀ U₀ F₀ = 𝟙 K ∧
      ∀ i, s.app _ i = V i := by
  obtain ⟨g, hg⟩ := exists_hom_vertexSubcomplex V
  obtain ⟨s, hs, hsp⟩ := exists_section_extending hq hF₀ (vertexSubcomplex K) mem_vertexSubcomplex
    g (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const y
      refine (NatTrans.naturality_apply (g ≫ proj q Z₀ U₀ F₀) _ _).trans ?_
      exact congrArg (K.map _) ((congrArg ((proj q Z₀ U₀ F₀).app _) (hg v)).trans (hV v))))
    fun i m z hz w => by
      rw [hg]
      exact hinit i m z hz w
  exact ⟨s, hsp, fun i => (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌))
    ⟨i, mem_vertexSubcomplex i⟩).trans (hg i)⟩

end intervalFamilies

end InfinityCat
