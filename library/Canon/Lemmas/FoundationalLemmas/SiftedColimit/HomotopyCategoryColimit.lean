/-
A colimit in the homotopy category that is no sifted colimit.
-/
import Canon.InfinityCat.SiftedColimit
import Canon.Lemmas.FoundationalLemmas.CoCartesianMorphism.TriangleCone
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# A colimit in the homotopy category that is not a sifted colimit

Glue the space `K(ZMod 2, 2)` to the sequence `0 ≤ 1 ≤ ⋯` as its top: the quasicategory
`toppedSequence` is the base change of the cone over that space along the map that tests the
elements of `ℕ` with a top element for being the top.  Its homotopy category is the ordered set,
so the top is the colimit of the sequence there.  A cocone under the sequence with that vertex is
not a colimit: its cocones form the space `K(ZMod 2, 2)`, which has a sphere without filler.

## Main results

* `FoundationalLemmas.SiftedColimit.exists_isColimit_hoFunctor_and_not_isSiftedColimit`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FoundationalLemmas.TriangleCone

namespace FoundationalLemmas.SiftedColimit

/-- The map to `Δ[1]` that tests for being the top. -/
def testTop : nerve (WithTop ℕ) ⟶ (Δ[1] : SSet.{0}) where
  app n := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i ↦ if x.obj i = ⊤ then (1 : Fin 2) else 0, fun i j hij ↦ by
      dsimp only
      split_ifs with hi hj
      exacts [le_rfl, absurd (top_le_iff.1 (hi ▸ (x.map (homOfLE hij)).le)) hj, Fin.zero_le _,
        le_rfl]⟩)
  naturality _ _ _ := rfl

/-- The sequence of the natural numbers with the space `K(ZMod 2, 2)` as its top. -/
noncomputable abbrev toppedSequence : SSet.{0} := pullback proj testTop

/-- The sequence with that top is a quasicategory. -/
instance quasicategory_toppedSequence : Quasicategory toppedSequence :=
  have := innerFibration_proj
  have : InnerFibration (pullback.snd proj testTop) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback proj testTop)
      innerFibration_proj.mem⟩
  quasicategory_of_innerFibration (pullback.snd proj testTop)

variable {X : SSet.{0}}

/-- The map to the cone over a map to the interval with all colours zero. -/
def zeroColour (φ : X ⟶ (Δ[1] : SSet.{0})) : X ⟶ triangleCone where
  app n := ↾fun s ↦ ⟨(stdSimplex.objEquiv (φ.app n s), fun _ ↦ 0),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl⟩
  naturality n m θ := ConcreteCategory.ext_apply fun s ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg stdSimplex.objEquiv (NatTrans.naturality_apply φ θ s)).trans rfl
    · rfl

/-- The colourless lift of a map to the ordered set. -/
noncomputable def zeroLift (a : X ⟶ nerve (WithTop ℕ)) : X ⟶ toppedSequence :=
  pullback.lift (zeroColour (a ≫ testTop)) a (by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.ext_apply fun s ↦ ?_)
    exact stdSimplex.objEquiv.symm_apply_apply ((a ≫ testTop).app n s))

/-- The colour of a map to the cone at a triangle. -/
def colourAt (f : X ⟶ triangleCone) (s : X _⦋2⦌) : ZMod 2 :=
  (f.app _ s).1.2 (𝟙 _)

/-- The colours of the image of a simplex are those of its triangles. -/
theorem colour_app (f : X ⟶ triangleCone) {n : SimplexCategory} (s : X.obj (op n))
    (e : ⦋2⦌ ⟶ n) : (f.app _ s).1.2 e = colourAt f (X.map e.op s) :=
  ((congrArg (fun t ↦ t.1.2 (𝟙 _)) (NatTrans.naturality_apply f e.op s)).trans
    (congrArg (f.app _ s).1.2 (Category.id_comp e))).symm

/-- Maps to the cone are determined by their shapes and the colours of triangles. -/
theorem cone_hom_ext {f g : X ⟶ triangleCone} (h : f ≫ proj = g ≫ proj)
    (hc : ∀ s, colourAt f s = colourAt g s) : f = g := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.ext_apply fun s ↦ ?_)
  refine Subtype.ext (Prod.ext ?_ (funext fun e ↦ ?_))
  · exact stdSimplex.objEquiv.symm.injective (congrArg (fun φ ↦ φ.app (op n) s) h)
  · exact (colour_app f s e).trans ((hc _).trans (colour_app g s e).symm)

/-- The diagram: the sequence. -/
noncomputable def sequence : nerve ℕ ⟶ toppedSequence :=
  zeroLift (nerveMap (WithTop.coe_mono (α := ℕ)).functor)

/-- The vertex at the top. -/
noncomputable def topVertex : toppedSequence _⦋0⦌ :=
  SSet.yonedaEquiv (zeroLift (SSet.const (nerveEquiv.symm (⊤ : WithTop ℕ))))

/-- Maps to `Δ[1]` are determined by their values on the vertices. -/
theorem interval_hom_ext {f g : X ⟶ (Δ[1] : SSet.{0})}
    (h : ∀ v, f.app (op ⦋0⦌) v = g.app _ v) : f = g := by
  ext ⟨n⟩ s
  apply SSet.stdSimplex.ext
  intro i
  have e : ∀ φ : X ⟶ (Δ[1] : SSet.{0}),
      (stdSimplex.objEquiv (φ.app (op n) s)).toOrderHom i =
        (stdSimplex.objEquiv
          (φ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ n i).op s))).toOrderHom 0 := fun φ ↦
    (congrArg (fun t : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ (stdSimplex.objEquiv t).toOrderHom 0)
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ n i).op s)).symm
  exact (e f).trans ((congrArg (fun t : (Δ[1] : SSet.{0}) _⦋0⦌ ↦
    (stdSimplex.objEquiv t).toOrderHom 0) (h _)).trans (e g).symm)

section Fibre

variable {K Y : SSet.{0}} (w : Y ⟶ triangleCone)
  (hw : w ≫ proj = SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- The colour of the cocone of a family in the fibre at a triangle. -/
def coconeColour {n : SimplexCategory} (z : ((K ⊗ Y) ⊗ Δ[1] : SSet.{0}).obj (op n))
    (e : ⦋2⦌ ⟶ n) : ZMod 2 :=
  if (stdSimplex.objEquiv z.2).toOrderHom (e.toOrderHom 0) = 1 then (w.app _ z.1.2).1.2 e else 0

include hw in
/-- The colours of the cocone of a family in the fibre are a cocycle. -/
theorem isCocycle_coconeColour {n : SimplexCategory}
    (z : ((K ⊗ Y) ⊗ Δ[1] : SSet.{0}).obj (op n)) :
    IsCocycle (stdSimplex.objEquiv z.2) (coconeColour w z) where
  degenerate e he := by
    rw [coconeColour]
    split_ifs
    exacts [(w.app _ z.1.2).2.degenerate e he, rfl]
  overZero e he := if_neg (by rw [he]; decide)
  cocycle y hy := by
    have hone : ∀ i, (stdSimplex.objEquiv z.2).toOrderHom (y.toOrderHom i) = 1 := fun i ↦
      le_antisymm (Fin.le_last _) (hy.symm.trans_le
        ((stdSimplex.objEquiv z.2).toOrderHom.monotone (y.toOrderHom.monotone (Fin.zero_le _))))
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ((w.app _ z.1.2).2.cocycle y ?_)
    · exact if_pos (hone _)
    · exact congrArg (fun t : (Δ[1] : SSet.{0}).obj (op n) ↦
          (stdSimplex.objEquiv t).toOrderHom (y.toOrderHom 0))
        (congrArg (fun φ : Y ⟶ (Δ[1] : SSet.{0}) ↦ φ.app (op n) z.1.2) hw)

/-- The map to the cone of the cocone of a family in the fibre: zero unless a triangle lies over
the end. -/
def coconeCone : (K ⊗ Y) ⊗ Δ[1] ⟶ triangleCone where
  app n := ↾fun z ↦ ⟨(stdSimplex.objEquiv z.2, coconeColour w z), isCocycle_coconeColour w hw z⟩
  naturality n m θ := ConcreteCategory.ext_apply fun z ↦ by
    refine Subtype.ext (Prod.ext rfl (funext fun e ↦ ?_))
    change coconeColour w (((K ⊗ Y) ⊗ Δ[1]).map θ z) e = coconeColour w z (e ≫ θ.unop)
    unfold coconeColour
    refine if_congr Iff.rfl ?_ rfl
    exact congrArg (fun t ↦ t.1.2 e) (NatTrans.naturality_apply w θ z.1.2)

include hw in
/-- The cocone under the sequence of a family in the fibre over the top. -/
theorem exists_cocone :
    ∃ (G : (nerve ℕ ⊗ Y) ⊗ Δ[1] ⟶ toppedSequence) (v : Y ⟶ toppedSequence),
      v ≫ pullback.fst _ _ = w ∧ v ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⊤) ∧
        G ≫ pullback.snd _ _ ≫ testTop = snd _ _ ∧ ι₀ ≫ G = fst _ _ ≫ sequence ∧
        ι₁ ≫ G = snd _ _ ≫ v := by
  obtain ⟨a, ha₀, ha₁⟩ := exists_nerve_homotopy
    (fst (nerve ℕ) Y ≫ nerveMap (WithTop.coe_mono (α := ℕ)).functor)
    (SSet.const (nerveEquiv.symm (⊤ : WithTop ℕ))) (fun _ ↦ by
      refine le_top.trans (le_of_eq ?_)
      exact (nerveEquiv.apply_symm_apply _).symm.trans
        (congrArg nerveEquiv (const_app_zero (Y := nerve (WithTop ℕ)) _ _).symm))
  have hG : coconeCone w hw ≫ proj = a ≫ testTop := by
    refine interval_hom_ext fun ⟨⟨k, y⟩, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases t
    · refine Eq.trans ?_ (congrArg (testTop.app _)
        (congrArg (fun φ : _ ⟶ nerve (WithTop ℕ) ↦ φ.app (op ⦋0⦌) (k, y)) ha₀)).symm
      apply SSet.stdSimplex.ext
      intro i
      change (0 : Fin 2) = if ((k.obj 0 : ℕ) : WithTop ℕ) = ⊤ then 1 else 0
      exact (if_neg WithTop.coe_ne_top).symm
    · refine Eq.trans ?_ (congrArg (testTop.app _)
        (congrArg (fun φ : _ ⟶ nerve (WithTop ℕ) ↦ φ.app (op ⦋0⦌) (k, y)) ha₁)).symm
      apply SSet.stdSimplex.ext
      intro i
      change (1 : Fin 2) = if (⊤ : WithTop ℕ) = ⊤ then 1 else 0
      exact (if_pos rfl).symm
  have hv : w ≫ proj = SSet.const (nerveEquiv.symm (⊤ : WithTop ℕ)) ≫ testTop := by
    rw [hw]
    refine interval_hom_ext fun v ↦ ?_
    apply SSet.stdSimplex.ext
    intro i
    change (1 : Fin 2) = if (⊤ : WithTop ℕ) = ⊤ then 1 else 0
    exact (if_pos rfl).symm
  refine ⟨pullback.lift _ _ hG, pullback.lift w _ hv, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, ?_, ?_, ?_⟩
  · rw [← pullback.condition, ← Category.assoc, pullback.lift_fst]
    rfl
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, sequence, zeroLift, pullback.lift_fst]
      refine cone_hom_ext ?_ fun s ↦ ?_
      · rw [Category.assoc, hG, ← Category.assoc, ha₀, Category.assoc, Category.assoc]
        congr 1
      · exact if_neg (t := (w.app _ s.2).1.2 (𝟙 _)) (fun h : (0 : Fin 2) = 1 ↦
          absurd h (by decide))
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, sequence, zeroLift, pullback.lift_snd,
        ha₀]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      refine cone_hom_ext ?_ fun s ↦ ?_
      · rw [Category.assoc, hG, ← Category.assoc, ha₁, Category.assoc, hv]
        rfl
      · change (if (1 : Fin 2) = 1 then _ else (0 : ZMod 2)) = _
        exact if_pos rfl
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ha₁]
      rfl

end Fibre

variable {Y : SSet.{0}}

/-- A simplex in the slice under the sequence from a cocone of a family of vertices. -/
noncomputable def toSlice {G : (nerve ℕ ⊗ Y) ⊗ Δ[1] ⟶ toppedSequence} {v : Y ⟶ toppedSequence}
    (h₀ : ι₀ ≫ G = fst _ _ ≫ sequence) (h₁ : ι₁ ≫ G = snd _ _ ≫ v) : Y ⟶ altSlice sequence where
  app n := ↾fun y ↦ ⟨((nerve ℕ ◁ SSet.yonedaEquiv.symm y) ▷ Δ[1] ≫ G,
      SSet.yonedaEquiv.symm y ≫ v), by
    constructor
    · rw [ι₀_comp_assoc, h₀]
      rfl
    · rw [ι₁_comp_assoc, h₁]
      rfl⟩
  naturality n m θ := ConcreteCategory.ext_apply fun y ↦ by
    have h : SSet.yonedaEquiv.symm (Y.map θ y) =
        stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm y := by
      apply SSet.yonedaEquiv.injective
      exact (Equiv.apply_symm_apply _ _).trans ((congrArg (Y.map θ)
        (Equiv.apply_symm_apply SSet.yonedaEquiv y).symm).trans
          (yonedaEquiv_naturality θ.unop (SSet.yonedaEquiv.symm y)))
    refine altSlice.obj_ext ?_ ?_
    · change (nerve ℕ ◁ SSet.yonedaEquiv.symm (Y.map θ y)) ▷ Δ[1] ≫ G =
        (nerve ℕ ◁ stdSimplex.map θ.unop) ▷ Δ[1] ≫
          (nerve ℕ ◁ SSet.yonedaEquiv.symm y) ▷ Δ[1] ≫ G
      rw [h, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    · change SSet.yonedaEquiv.symm (Y.map θ y) ≫ v =
        stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm y ≫ v
      rw [h, Category.assoc]

/-- Two maps out of a cylinder into the sequence with the space as its top that have the same
ends, the start over the natural numbers, are equal. -/
theorem cylinder_ext {f g : X ⊗ Δ[1] ⟶ toppedSequence} (h₀ : ι₀ ≫ f = ι₀ ≫ g)
    (h₁ : ι₁ ≫ f = ι₁ ≫ g) (hf : f ≫ pullback.snd _ _ ≫ testTop = snd _ _) : f = g := by
  have hnerve : f ≫ pullback.snd _ _ = g ≫ pullback.snd _ _ := nerve_homotopy_ext
    (by rw [← Category.assoc, h₀, Category.assoc]) (by rw [← Category.assoc, h₁, Category.assoc])
  have hproj : ∀ k : X ⊗ Δ[1] ⟶ toppedSequence,
      (k ≫ pullback.fst _ _) ≫ proj = (k ≫ pullback.snd _ _) ≫ testTop := fun k ↦ by
    rw [Category.assoc, Category.assoc, pullback.condition]
  refine pullback.hom_ext (cone_hom_ext ((hproj f).trans ((congrArg (· ≫ testTop) hnerve).trans
    (hproj g).symm)) fun s ↦ ?_) hnerve
  by_cases ht : (stdSimplex.objEquiv s.2).toOrderHom 0 = 1
  · obtain ⟨x, t⟩ := s
    have ht' : t = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : X ⟶ Δ[1]).app _ x := by
      apply SSet.stdSimplex.ext
      intro i
      exact le_antisymm (Fin.le_last _) (ht.symm.trans_le
        ((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le i)))
    subst ht'
    exact congrArg (fun φ : X ⟶ toppedSequence ↦ colourAt (φ ≫ pullback.fst _ _) x) h₁
  · have hz : ∀ k : X ⊗ Δ[1] ⟶ toppedSequence, k ≫ pullback.snd _ _ = f ≫ pullback.snd _ _ →
        colourAt (k ≫ pullback.fst _ _) s = 0 := fun k hk ↦ by
      refine ((k ≫ pullback.fst _ _).app _ s).2.overZero _ ?_
      have e := congrArg (fun φ : X ⊗ Δ[1] ⟶ (Δ[1] : SSet.{0}) ↦
          (stdSimplex.objEquiv (φ.app _ s)).toOrderHom 0)
        ((hproj k).trans ((congrArg (· ≫ testTop) hk).trans ((Category.assoc _ _ _).trans hf)))
      exact e.trans ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right ht)
    rw [hz f rfl, hz g hnerve.symm]

/-- The colouring of the triangles of the boundary of a tetrahedron that marks one face. -/
def markFace (e : ⦋2⦌ ⟶ ⦋3⦌) : ZMod 2 :=
  if e.toOrderHom 0 = 1 ∧ e.toOrderHom 1 = 2 ∧ e.toOrderHom 2 = 3 then 1 else 0

/-- Degenerate triangles are not marked. -/
theorem markFace_eq_zero {e : ⦋2⦌ ⟶ ⦋3⦌} (he : ¬ Function.Injective e.toOrderHom) :
    markFace e = 0 := by
  refine if_neg fun h ↦ he fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> first | rfl | (simp_all)

/-- The sphere in the space at the top that has no filler. -/
def markedSphere : (∂Δ[3] : SSet.{0}) ⟶ triangleCone where
  app n := ↾fun x ↦ ⟨(SimplexCategory.const n.unop ⦋1⦌ 1,
      fun e ↦ markFace (e ≫ stdSimplex.objEquiv x.1)),
    fun e he ↦ markFace_eq_zero fun h ↦ he fun a b hab ↦
      h (congrArg (stdSimplex.objEquiv x.1).toOrderHom hab),
    fun e he ↦ absurd (show (1 : Fin 2) = 0 from he) (by decide),
    fun y _ ↦ by
      simp only [Category.assoc]
      refine sum_face_eq_zero_of_not_injective (fun e he ↦ markFace_eq_zero he) fun hinj ↦ ?_
      refine ((∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).map y.op x.2) ?_
      exact Finite.surjective_of_injective hinj⟩
  naturality _ _ θ := ConcreteCategory.ext_apply fun x ↦ by
    refine Subtype.ext (Prod.ext rfl (funext fun e ↦ ?_))
    exact congrArg markFace (Category.assoc e θ.unop _).symm

/-- A vertex of the slice under the sequence over the top is not strongly initial. -/
theorem not_isStronglyInitial (s : (altSlice sequence) _⦋0⦌) (hs : s.1.2 = SSet.const topVertex) :
    ¬ IsStronglyInitial s := by
  intro hinit
  have hw : markedSphere ≫ proj = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
    interval_hom_ext fun _ ↦ rfl
  obtain ⟨G, v, hv, hv', hG, h₀, h₁⟩ := exists_cocone markedSphere hw
  have hstart : (toSlice h₀ h₁).app _ (boundaryVertex 2 0) = s := by
    have hv0 : SSet.yonedaEquiv.symm (boundaryVertex 2 0) ≫ v = SSet.const topVertex := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hv, const_comp, topVertex, ← SSet.yonedaEquiv_comp, zeroLift,
          pullback.lift_fst]
        refine SSet.yonedaEquiv.injective (Eq.trans ?_ (yonedaEquiv_const _).symm)
        have hdeg : ∀ e : ⦋2⦌ ⟶ ⦋0⦌, ¬ Function.Injective e.toOrderHom := fun e he ↦
          absurd (he (Subsingleton.elim (α := Fin 1) (e.toOrderHom 0) (e.toOrderHom 1)))
            (by decide)
        refine Subtype.ext (Prod.ext ?_ (funext fun e ↦ ?_))
        · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
          change (1 : Fin 2) = if (⊤ : WithTop ℕ) = ⊤ then 1 else 0
          exact (if_pos rfl).symm
        · exact ((SSet.yonedaEquiv _ : triangleCone _⦋0⦌).2.degenerate e (hdeg e)).trans
            ((SSet.yonedaEquiv _ : triangleCone _⦋0⦌).2.degenerate e (hdeg e)).symm
      · rw [Category.assoc, hv', const_comp]
        refine Eq.trans (by ext d x; rfl) (congrArg SSet.const ?_)
        rw [topVertex, ← SSet.yonedaEquiv_comp, zeroLift, pullback.lift_snd]
        exact (yonedaEquiv_const (X := nerve (WithTop ℕ)) _).symm
    refine altSlice.obj_ext (cylinder_ext ?_ ?_ ?_) (hv0.trans hs.symm)
    · rw [((toSlice h₀ h₁).app _ (boundaryVertex 2 0)).2.1, s.2.1]
    · rw [((toSlice h₀ h₁).app _ (boundaryVertex 2 0)).2.2, s.2.2]
      exact congrArg (snd _ _ ≫ ·) (hv0.trans hs.symm)
    · change ((nerve ℕ ◁ SSet.yonedaEquiv.symm _) ▷ Δ[1] ≫ G) ≫ _ = _
      rw [Category.assoc, hG, whiskerRight_snd]
  obtain ⟨τ, hτ⟩ := hinit 2 (toSlice h₀ h₁) hstart
  set z := SSet.yonedaEquiv (τ ≫ altSlice.forget _ ≫ pullback.fst _ _) with hz
  have hrestrict : ∂Δ[3].ι ≫ τ ≫ altSlice.forget _ ≫ pullback.fst _ _ = markedSphere := by
    rw [← Category.assoc, hτ, ← hv, ← Category.assoc]
    congr 1
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.ext_apply fun y ↦ ?_)
    exact (SSet.yonedaEquiv_comp _ v).trans (congrArg (v.app n) (Equiv.apply_symm_apply _ y))
  have hmem : ∀ {k : ℕ} (e : ⦋k⦌ ⟶ ⦋3⦌), k ≤ 2 →
      stdSimplex.objEquiv.symm e ∈ (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).obj (op ⦋k⦌) :=
    fun {k} e hk hsurj ↦ by
      have := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at this
      omega
  have hval : ∀ {k : ℕ} (e : ⦋k⦌ ⟶ ⦋3⦌) (hk : k ≤ 2), triangleCone.map e.op z =
      markedSphere.app _ ⟨_, hmem e hk⟩ := fun {k} e hk ↦ by
    refine Eq.trans ?_ (congrArg (fun φ : (∂Δ[3] : SSet.{0}) ⟶ triangleCone ↦
      φ.app _ ⟨_, hmem e hk⟩) hrestrict)
    refine (NatTrans.naturality_apply (τ ≫ altSlice.forget _ ≫ pullback.fst _ _) e.op
      (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))).symm.trans ?_
    refine congrArg ((τ ≫ altSlice.forget _ ≫ pullback.fst _ _).app _) ?_
    exact stdSimplex.objEquiv.injective (Category.comp_id e)
  have hshape : z.1.1.toOrderHom 0 = 1 :=
    congrArg (fun t : triangleCone _⦋0⦌ ↦ t.1.1.toOrderHom 0)
      (hval (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (by omega))
  have hc : ∀ j : Fin 4, z.1.2 (SimplexCategory.δ j) = markFace (SimplexCategory.δ j) := fun j ↦ by
    have := congrArg (fun t : triangleCone _⦋2⦌ ↦ t.1.2 (𝟙 _))
      (hval (SimplexCategory.δ j) le_rfl)
    exact this
  have hsum := z.2.cocycle (𝟙 _) hshape
  simp only [Category.comp_id, hc] at hsum
  exact absurd hsum (by decide)

/-- The ordered component of a colourless lift. -/
theorem zeroLift_snd (a : X ⟶ nerve (WithTop ℕ)) : zeroLift a ≫ pullback.snd _ _ = a :=
  pullback.lift_snd _ _ _

/-- Edges of the sequence with the space as its top are determined by their ends. -/
theorem edge_ext {a b : toppedSequence _⦋0⦌} (e e' : Edge a b) : e = e' := by
  have hdeg : ∀ f : ⦋2⦌ ⟶ ⦋1⦌, ¬ Function.Injective f.toOrderHom := fun f hf ↦ by
    have := Fintype.card_le_of_injective _ hf
    simp at this
  have hsnd : (pullback.snd proj testTop).app _ e.edge =
      (pullback.snd proj testTop).app _ e'.edge := by
    have h₀ := (e.map (pullback.snd proj testTop)).src_eq.trans
      (e'.map (pullback.snd proj testTop)).src_eq.symm
    have h₁ := (e.map (pullback.snd proj testTop)).tgt_eq.trans
      (e'.map (pullback.snd proj testTop)).tgt_eq.symm
    exact ComposableArrows.ext₁ (congrArg (fun v : ComposableArrows (WithTop ℕ) 0 ↦ v.obj 0) h₀)
      (congrArg (fun v : ComposableArrows (WithTop ℕ) 0 ↦ v.obj 0) h₁) (Subsingleton.elim _ _)
  refine Edge.ext (app_ext_of_isPullback (IsPullback.of_hasPullback proj testTop) ?_ hsnd)
  refine Subtype.ext (Prod.ext ?_ (funext fun f ↦ ?_))
  · refine stdSimplex.objEquiv.symm.injective ?_
    have h := fun z ↦ congrArg (fun φ : toppedSequence ⟶ (Δ[1] : SSet.{0}) ↦
      φ.app (op ⦋1⦌) z) (pullback.condition (f := proj) (g := testTop))
    exact (h e.edge).trans ((congrArg (testTop.app _) hsnd).trans (h e'.edge).symm)
  · exact (((pullback.fst proj testTop).app _ e.edge).2.degenerate f (hdeg f)).trans
      (((pullback.fst proj testTop).app _ e'.edge).2.degenerate f (hdeg f)).symm

/-- The ordered value of a vertex. -/
noncomputable def level (a : toppedSequence _⦋0⦌) : WithTop ℕ :=
  nerveEquiv ((pullback.snd proj testTop).app _ a)

/-- A vertex is determined by its ordered value. -/
theorem eq_of_level_eq {a b : toppedSequence _⦋0⦌} (h : level a = level b) : a = b := by
  have hsnd := nerveEquiv.injective h
  refine app_ext_of_isPullback (IsPullback.of_hasPullback proj testTop) ?_ hsnd
  have hdeg : ∀ f : ⦋2⦌ ⟶ ⦋0⦌, ¬ Function.Injective f.toOrderHom := fun f hf ↦
    absurd (hf (Subsingleton.elim (α := Fin 1) (f.toOrderHom 0) (f.toOrderHom 1))) (by decide)
  refine Subtype.ext (Prod.ext ?_ (funext fun f ↦ ?_))
  · refine stdSimplex.objEquiv.symm.injective ?_
    have h := fun z ↦ congrArg (fun φ : toppedSequence ⟶ (Δ[1] : SSet.{0}) ↦
      φ.app (op ⦋0⦌) z) (pullback.condition (f := proj) (g := testTop))
    exact (h a).trans ((congrArg (testTop.app _) hsnd).trans (h b).symm)
  · exact (((pullback.fst proj testTop).app _ a).2.degenerate f (hdeg f)).trans
      (((pullback.fst proj testTop).app _ b).2.degenerate f (hdeg f)).symm

/-- There is an edge between two vertices whose values are in order. -/
theorem nonempty_edge {a b : toppedSequence _⦋0⦌} (h : level a ≤ level b) :
    Nonempty (Edge a b) := by
  let E : Δ[1] ⟶ toppedSequence :=
    zeroLift (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h) : (nerve (WithTop ℕ)) _⦋1⦌))
  have hE : (pullback.snd proj testTop).app _ (SSet.yonedaEquiv E) =
      ComposableArrows.mk₁ (homOfLE h) := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (zeroLift_snd _)).trans (Equiv.apply_symm_apply _ _)
  refine ⟨Edge.mk (SSet.yonedaEquiv E) (eq_of_level_eq ?_) (eq_of_level_eq ?_)⟩
  · exact (congrArg nerveEquiv ((δ_naturality_apply _ _ _).trans
      (congrArg ((nerve (WithTop ℕ)).δ 1) hE))).trans rfl
  · exact (congrArg nerveEquiv ((δ_naturality_apply _ _ _).trans
      (congrArg ((nerve (WithTop ℕ)).δ 0) hE))).trans rfl

/-- The edges go upwards. -/
theorem level_le {a b : toppedSequence _⦋0⦌} (e : Edge a b) : level a ≤ level b := by
  let f := e.map (pullback.snd proj testTop)
  refine le_trans (le_of_eq (congrArg nerveEquiv f.src_eq).symm) ?_
  exact (f.edge.map (homOfLE (Fin.zero_le 1))).le.trans (le_of_eq (congrArg nerveEquiv f.tgt_eq))

/-- A morphism of the homotopy category goes upwards. -/
theorem level_le_of_hom {a b : (hoFunctor.obj toppedSequence)} (m : a ⟶ b) :
    level a.as.as ≤ level b.as.as := by
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (E := toppedSequence) (x := a.as.as) (y := b.as.as) m
  exact level_le e

/-- The homotopy category has at most one morphism between two objects. -/
theorem hom_eq {a b : (hoFunctor.obj toppedSequence)} (m m' : a ⟶ b) : m = m' := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := toppedSequence) (x := a.as.as) (y := b.as.as) m
  obtain ⟨e', rfl⟩ :=
    TwoCells.exists_homMk_eq (E := toppedSequence) (x := a.as.as) (y := b.as.as) m'
  rw [edge_ext e e']

/-- A morphism of the homotopy category between vertices in order. -/
noncomputable def homOfLevel {a b : (hoFunctor.obj toppedSequence)}
    (h : level a.as.as ≤ level b.as.as) : a ⟶ b :=
  Truncated.HomotopyCategory.homMk (nonempty_edge h).some.toTruncated

/-- The value of the vertex at the top is the top. -/
theorem level_top : level topVertex = ⊤ := by
  rw [level, topVertex, ← SSet.yonedaEquiv_comp, zeroLift, pullback.lift_snd]
  exact (congrArg nerveEquiv (yonedaEquiv_const (X := nerve (WithTop ℕ)) _)).trans
    (nerveEquiv.apply_symm_apply _)

/-- The values of the sequence are the natural numbers. -/
theorem level_sequence (k : (nerve ℕ) _⦋0⦌) :
    level (sequence.app _ k) = ((nerveEquiv k : ℕ) : WithTop ℕ) :=
  congrArg nerveEquiv (congrArg (fun φ : nerve ℕ ⟶ nerve (WithTop ℕ) ↦ φ.app (op ⦋0⦌) k)
    (pullback.lift_snd _ _ _))

/-- **A colimit in the homotopy category need not be a sifted colimit**: in some quasicategory a
diagram indexed by the nerve of `ℕ`, which is sifted, has a colimit in the homotopy category at
a vertex that is no sifted colimit of the diagram. -/
theorem exists_isColimit_hoFunctor_and_not_isSiftedColimit :
    ∃ (C : SSet.{0}) (_ : Quasicategory C) (p : nerve ℕ ⟶ C) (x : C _⦋0⦌),
      IsSifted (nerve ℕ) ∧
        (∃ c : Cocone (hoFunctor.map p).toFunctor,
          c.pt = Truncated.HomotopyCategory.mk x ∧ Nonempty (IsColimit c)) ∧
        ¬ IsSiftedColimit p x := by
  refine ⟨toppedSequence, inferInstance, sequence, topVertex, isSifted_nerve_of_semilatticeSup ℕ,
    ⟨{ pt := Truncated.HomotopyCategory.mk topVertex
       ι := { app := fun k ↦ homOfLevel (by
         change level _ ≤ level topVertex
         exact le_top.trans_eq level_top.symm)
              naturality := fun _ _ _ ↦ hom_eq _ _ } }, rfl,
      ⟨{ desc := fun c ↦ homOfLevel ?_
         fac := fun _ _ ↦ hom_eq _ _
         uniq := fun _ _ _ ↦ hom_eq _ _ }⟩⟩, ?_⟩
  · change level topVertex ≤ level c.pt.as.as
    refine le_of_eq_of_le level_top ?_
    by_contra hc
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (fun h ↦ hc (le_of_eq h.symm))
    have := level_le_of_hom (c.ι.app (Truncated.HomotopyCategory.mk (nerveEquiv.symm (n + 1))))
    refine absurd
      ((level_sequence (nerveEquiv.symm (n + 1))).symm.trans_le (this.trans_eq hn.symm)) ?_
    rw [Equiv.apply_symm_apply]
    exact fun h ↦ Nat.not_succ_le_self n (WithTop.coe_le_coe.1 h)
  · rintro ⟨-, h, hh, hx, hinit⟩
    have key : ∀ (q : nerve ℕ ⟶ toppedSequence), q = sequence →
        ∀ s : (altSlice q) _⦋0⦌, s.1.2 = SSet.const topVertex → ¬ IsStronglyInitial s := by
      rintro q rfl s hs
      exact not_isStronglyInitial s hs
    exact key _ hh (altSlice.coconeVertex h topVertex hx) rfl hinit

end FoundationalLemmas.SiftedColimit
