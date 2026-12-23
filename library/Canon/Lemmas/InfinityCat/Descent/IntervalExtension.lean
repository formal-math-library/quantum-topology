import Canon.Lemmas.InfinityCat.Descent.Band
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport
import Canon.Lemmas.SSet.JoyalHorn.VertexSets
import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing

/-!
# Extending families on intervals into a left fibration

Let `q : E ⟶ A ⊗ K` be a left fibration and `b : Δ[k] ⟶ K`.  A family over `b` is a map `u` from
`Δ[k] ⊗ Z` to `A` with a map `f` from the intervals of `⦋k⦌`, times `Z`, to `E` over `u` at the
reversed left ends and `b` at the right ends.  Given on the boundary and on a subcomplex `Z₀` of
`Z`, it extends as soon as the values at the interval `(k, k)`, over the first vertices of the
simplices outside `Z₀`, are initial in their fibres over `K`: all but the column of the intervals
`(a, k)` is a left anodyne extension, and the column fills in the fibre over `b k`, defining `u`.
This is the construction of the functor of a representable pairing (Lurie, *Higher algebra*,
Section 5.2.1).

## Main definitions and results

* `SSet.Intervals.lowMap`, `SSet.Intervals.column`.
* `SSet.Intervals.exists_family_extension`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat (boundaryVertex IsFibrewiseInitialOver)

namespace SSet.Intervals

open SimplexCategory (leftCopy rightCopy edgewise)

variable {k : ℕ}

/-- The reversed left ends of the intervals of a chain. -/
def lowMap (k : ℕ) : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⟶ Δ[k] where
  app d := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (low (d := d.unop.len) z i).rev,
      fun _ _ h => Fin.rev_le_rev.2 (low_antitone z h)⟩)
  naturality {d e} θ := by
    ext z
    refine stdSimplex.ext _ _ fun i => ?_
    exact congrArg Fin.rev (low_map θ.unop z i)

/-- The chain of intervals `(rev (x i), k)`. -/
def columnSimplex {d : ℕ} (x : (Δ[k] : SSet.{u}) _⦋d⦌) :
    (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌ :=
  (stdSimplex.objEquiv (n := ⦋k⦌) (m := op (edgewise.obj ⦋d⦌))).symm
    (SimplexCategory.Hom.mk
      ⟨fun p => if h : (p : ℕ) ≤ d then (x ⟨d - p, by omega⟩).rev else Fin.last k,
        fun p q hpq => by
          have hpq' : (p : ℕ) ≤ q := hpq
          dsimp only
          split_ifs with h₁ h₂ h₂
          · exact Fin.rev_le_rev.2 (stdSimplex.monotone_apply x (Fin.le_def.2 (by dsimp; omega)))
          · exact Fin.le_last _
          · omega
          · exact le_rfl⟩)

theorem low_columnSimplex {d : ℕ} (x : (Δ[k] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    low (columnSimplex x) i = (x i).rev := by
  have h := SimplexCategory.leftCopy_val (m := ⦋d⦌) i
  simp only [SimplexCategory.len_mk] at h
  change dite _ _ _ = _
  rw [dif_pos (by omega)]
  exact congrArg (fun j => (x j).rev) (Fin.ext (by simp only [h]; omega))

theorem high_columnSimplex {d : ℕ} (x : (Δ[k] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    high (columnSimplex x) i = Fin.last k := by
  have h := SimplexCategory.rightCopy_val (m := ⦋d⦌) i
  simp only [SimplexCategory.len_mk] at h
  change dite _ _ _ = _
  rw [dif_neg (by omega)]

/-- The column of the intervals `(a, k)`. -/
def column (k : ℕ) : (Δ[k] : SSet.{u}) ⟶ edgewiseSubdivision.obj Δ[k] where
  app d := ↾fun x => columnSimplex (d := d.unop.len) x
  naturality {d e} θ := by
    ext x
    refine ext (d := e.unop.len) (fun i => ?_) fun i => ?_
    · refine (low_columnSimplex _ i).trans ?_
      exact ((low_map θ.unop (columnSimplex x) i).trans (low_columnSimplex x _)).symm
    · refine (high_columnSimplex _ i).trans ?_
      exact ((high_map θ.unop (columnSimplex x) i).trans (high_columnSimplex x _)).symm

theorem column_lowMap (k : ℕ) : column.{u} k ≫ lowMap k = 𝟙 _ := by
  ext d x
  refine stdSimplex.ext _ _ fun i => ?_
  exact (congrArg Fin.rev (low_columnSimplex x i)).trans (Fin.rev_rev _)

theorem column_toSelf (k : ℕ) :
    column.{u} k ≫ edgewiseSubdivision.toSelf (Δ[k] : SSet.{u}) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last k)) := by
  ext d x
  refine stdSimplex.ext _ _ fun i => ?_
  exact high_columnSimplex x i

instance mono_column (k : ℕ) : Mono (column.{u} k) :=
  mono_of_mono_fac (column_lowMap k)

/-- A chain whose left ends meet every index is a chain of the column. -/
theorem eq_column_of_surjective {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌)
    (hz : ∀ j, ∃ i, low z i = j) : z = (column k).app _ ((lowMap k).app _ z) := by
  refine ext (fun i => ?_) fun i => ?_
  · refine ((low_columnSimplex _ i).trans ?_).symm
    exact Fin.rev_rev _
  · obtain ⟨l, hl⟩ := hz (Fin.last k)
    refine (le_antisymm (Fin.le_last _) ?_).trans (high_columnSimplex _ i).symm
    exact hl ▸ low_le_high z l i

theorem lowMap_mem_boundary {d : ℕ} {z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌}
    (hz : z ∈ (lowBoundary k).obj (op ⦋d⦌)) :
    (lowMap k).app _ z ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
  obtain ⟨j, hj⟩ := hz
  exact (mem_boundary_iff_notMem_range _).2
    ⟨j.rev, fun ⟨i, hi⟩ => hj i (Fin.rev_injective hi)⟩

theorem column_mem_lowBoundary {d : ℕ} {x : (Δ[k] : SSet.{u}) _⦋d⦌}
    (hx : (column k).app _ x ∈ (lowBoundary k).obj (op ⦋d⦌)) :
    x ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
  have h := lowMap_mem_boundary hx
  rwa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, column_lowMap] at h

theorem column_zero_mem (hk : 0 < k) :
    (column k).app _ (stdSimplex.obj₀Equiv.symm 0) ∈
      (subdividedBoundary.{u} k).obj (op ⦋0⦌) := by
  refine ⟨0, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' := ((low_columnSimplex _ i).symm.trans h)
    have : (stdSimplex.obj₀Equiv.{u} (n := k)).symm 0 i = 0 := rfl
    rw [this, Fin.rev_zero] at h'
    exact hk.ne' (congrArg Fin.val h')
  · exact hk.ne' (congrArg Fin.val ((high_columnSimplex _ i).symm.trans h))

variable {Z : SSet.{u}} (Z₀ : Z.Subcomplex)

/-- The reversed left ends, from the given part of a family to the given part of its diagram. -/
def lowGiven (k : ℕ) : ((subdividedBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶
    ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀ : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.ι _ ≫ lowMap k ▷ Z) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨⟨z, w⟩, h⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · exact Or.inl h
    · exact Or.inr (lowMap_mem_boundary (subdividedBoundary_le_lowBoundary k _ h)))

/-- The reversed left ends, on the chains whose left ends leave out an index or that lie over
`Z₀`. -/
def lowGivenFull (k : ℕ) : ((lowBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶
    ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀ : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.ι _ ≫ lowMap k ▷ Z) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨⟨z, w⟩, h⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    exact ((Subcomplex.mem_unionProd_iff _ _ _).1 h).imp_right lowMap_mem_boundary)

/-- The column, from the given part of a diagram to the chains that meet the extended part. -/
def columnGiven (k : ℕ) : ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀ : SSet.{u}) ⟶
    ((lowBoundary.{u} k).unionProd Z₀ : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.ι _ ≫ column k ▷ Z) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨⟨x, w⟩, h⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    refine ((Subcomplex.mem_unionProd_iff _ _ _).1 h).imp_right fun hx => ?_
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hx
    exact ⟨j.rev, fun i hi => hj ⟨i, Fin.rev_injective ((low_columnSimplex x i).symm.trans hi)⟩⟩)

theorem columnGiven_lowGivenFull (k : ℕ) : columnGiven Z₀ k ≫ lowGivenFull Z₀ k = 𝟙 _ := by
  rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, lowGivenFull,
    Subcomplex.lift_ι, ← Category.assoc, columnGiven, Subcomplex.lift_ι, Category.assoc,
    ← comp_whiskerRight, column_lowMap, id_whiskerRight, Category.comp_id]

theorem unionProd_subdividedBoundary_le (k : ℕ) :
    (subdividedBoundary.{u} k).unionProd Z₀ ≤ (lowBoundary k).unionProd Z₀ := fun ⟨⟨_⟩⟩ _ hx =>
  (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp_right
    fun h => subdividedBoundary_le_lowBoundary k _ h)

variable {A E K : SSet.{u}} {q : E ⟶ A ⊗ K}

/-- All but the column: the left anodyne part of the extension of a family. -/
theorem exists_low_extension (hq : leftFibrations q) (b : (Δ[k] : SSet.{u}) ⟶ K)
    (uU : ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀ : SSet.{u}) ⟶ A)
    (fU : ((subdividedBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶ E)
    (h₁ : fU ≫ q ≫ fst A K = lowGiven Z₀ k ≫ uU)
    (h₂ : fU ≫ q ≫ snd A K = Subcomplex.ι _ ≫ fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ b) :
    ∃ φ : ((lowBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE (unionProd_subdividedBoundary_le Z₀ k) ≫ φ = fU ∧
        φ ≫ q ≫ fst A K = lowGivenFull Z₀ k ≫ uU ∧
        φ ≫ q ≫ snd A K = Subcomplex.ι _ ≫ fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ b := by
  let L := lowBoundary.{u} k
  let sB := subdividedBoundary.{u} k
  let H : (L : SSet.{u}) ⊗ Z ⟶ A ⊗ K :=
    lift (Subcomplex.unionProd.ι₂ L Z₀ ≫ lowGivenFull Z₀ k ≫ uU)
      (fst _ Z ≫ L.ι ≫ edgewiseSubdivision.toSelf _ ≫ b)
  let start : ((boundaryInLow.{u} k).unionProd Z₀ : SSet.{u}) ⟶ (sB.unionProd Z₀ : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.ι _ ≫ L.ι ▷ Z) (by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨⟨z, w⟩, h⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      exact (Subcomplex.mem_unionProd_iff _ _ _).1 h)
  have hstart : (start ≫ fU) ≫ q = ((boundaryInLow.{u} k).unionProd Z₀).ι ≫ H := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, Category.assoc, lift_fst]
      ext d x
      exact congrArg (uU.app d) (Subtype.ext rfl)
    · rw [Category.assoc, Category.assoc, h₂, Category.assoc, lift_snd]
      ext d x
      rfl
  have hsolve : HasLiftingProperty ((boundaryInLow.{u} k).unionProd Z₀).ι q :=
    leftAnodyne_pushoutObjObjι' (Subcomplex.unionProd.pushoutObjObj (boundaryInLow.{u} k) Z₀)
      (leftAnodyne_lowBoundary k) q hq
  have sq : CommSq (start ≫ fU) ((boundaryInLow.{u} k).unionProd Z₀).ι q H := ⟨hstart⟩
  let f₀ : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⊗ (Z₀ : SSet.{u}) ⟶ E :=
    Subcomplex.unionProd.ι₁ sB Z₀ ≫ fU
  let φ : (L.unionProd Z₀ : SSet.{u}) ⟶ E :=
    (Subcomplex.unionProd.isPushout L Z₀).desc f₀ sq.lift (by
      ext d ⟨⟨z, hz⟩, w, hw⟩
      exact ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d)
        ⟨(⟨z, hz⟩, w), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hw)⟩).trans
          (congrArg (fU.app d) (Subtype.ext rfl))).symm)
  have hφ₁ : Subcomplex.unionProd.ι₁ L Z₀ ≫ φ = f₀ :=
    (Subcomplex.unionProd.isPushout L Z₀).inl_desc _ _ _
  have hφ₂ : Subcomplex.unionProd.ι₂ L Z₀ ≫ φ = sq.lift :=
    (Subcomplex.unionProd.isPushout L Z₀).inr_desc _ _ _
  refine ⟨φ, (Subcomplex.unionProd.isPushout sB Z₀).hom_ext ?_ ?_,
    (Subcomplex.unionProd.isPushout L Z₀).hom_ext ?_ ?_,
    (Subcomplex.unionProd.isPushout L Z₀).hom_ext ?_ ?_⟩
  · exact hφ₁
  · ext d ⟨⟨z, hz⟩, w⟩
    let zw : ((L : SSet.{u}) ⊗ Z).obj d := (⟨z, subdividedBoundary_le_lowBoundary k _ hz⟩, w)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₂ d) zw).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d)
      ⟨(⟨z, subdividedBoundary_le_lowBoundary k _ hz⟩, w),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)⟩).trans
      (congrArg (fU.app d) (Subtype.ext rfl))
  · rw [reassoc_of% hφ₁]
    refine (Category.assoc _ _ _).trans ?_
    rw [h₁]
    ext d x
    exact congrArg (uU.app d) (Subtype.ext rfl)
  · rw [reassoc_of% hφ₂, reassoc_of% sq.fac_right, lift_fst]
  · rw [reassoc_of% hφ₁]
    refine (Category.assoc _ _ _).trans ?_
    rw [h₂]
    ext d x
    rfl
  · rw [reassoc_of% hφ₂, reassoc_of% sq.fac_right, lift_snd]
    rfl

/-- The column fills in the fibre over the last vertex. -/
theorem exists_column_filling (b : (Δ[k] : SSet.{u}) ⟶ K)
    (hZ : 0 < k ∨ ∀ z : Z _⦋0⦌, z ∈ Z₀.obj (op ⦋0⦌))
    (φ : ((lowBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶ E)
    (hφ : φ ≫ q ≫ snd A K = Subcomplex.ι _ ≫ fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ b)
    (hinit : ∀ (n : ℕ) (z : Z _⦋n⦌), z ∉ Z₀.obj (op ⦋n⦌) →
      ∀ h : ((column k).app _ (stdSimplex.obj₀Equiv.symm 0),
          Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z) ∈
            ((lowBoundary.{u} k).unionProd Z₀).obj (op ⦋0⦌),
        IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (φ.app _ ⟨_, h⟩)) :
    ∃ τ : (Δ[k] : SSet.{u}) ⊗ Z ⟶ E, Subcomplex.ι _ ≫ τ = columnGiven Z₀ k ≫ φ ∧
      τ ≫ q ≫ snd A K =
        SSet.const (b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last k))) := by
  let bd : (Δ[k] : SSet.{u}).Subcomplex := ∂Δ[k]
  let topK : K _⦋0⦌ := b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last k))
  have hvert : ∀ w : ((Δ[k] : SSet.{u}) ⊗ Z) _⦋0⦌, w ∈ (bd.unionProd Z₀).obj (op ⦋0⦌) := by
    rintro ⟨x, z⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases hZ with hk | hz
    · refine Or.inr ((mem_boundary_iff_notMem_range _).2 ?_)
      by_cases hx : x 0 = 0
      · exact ⟨Fin.last k, fun ⟨i, hi⟩ => hk.ne' (by
          rw [Subsingleton.elim (α := Fin 1) i 0] at hi
          exact congrArg Fin.val (hi.symm.trans hx))⟩
      · exact ⟨0, fun ⟨i, hi⟩ => hx (by rwa [Subsingleton.elim (α := Fin 1) i 0] at hi)⟩
    · exact Or.inl (hz z)
  have hgφ : (columnGiven Z₀ k ≫ φ) ≫ q ≫ snd A K = (bd.unionProd Z₀).ι ≫ SSet.const topK := by
    rw [Category.assoc, hφ, ← Category.assoc (columnGiven Z₀ k), columnGiven, Subcomplex.lift_ι,
      Category.assoc, whiskerRight_fst_assoc, ← Category.assoc (column k), column_toSelf,
      const_comp, comp_const]
  refine SSet.EdgeExtension.exists_lift_of_boundaries (q ≫ snd A K) hvert (columnGiven Z₀ k ≫ φ)
    (SSet.const topK) hgφ fun n w _ hw a ha ha₀ => ?_
  obtain ⟨x, z⟩ := w
  have hz : z ∉ Z₀.obj (op ⦋n + 1⦌) := fun h =>
    hw ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
  have hx₀ : x 0 = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
      by_contra h
      exact hw ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩)))
    exact le_antisymm (hi ▸ stdSimplex.monotone_apply x (Fin.zero_le i)) (Fin.zero_le _)
  have hmem : ((column k).app _ (stdSimplex.obj₀Equiv.symm 0),
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op z) ∈
        ((lowBoundary.{u} k).unionProd Z₀).obj (op ⦋0⦌) := by
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases hZ with hk | hzz
    · exact Or.inr (subdividedBoundary_le_lowBoundary k _ (column_zero_mem hk))
    · exact Or.inl (hzz _)
  have he : a.app _ (boundaryVertex n 0) = φ.app _ ⟨_, hmem⟩ := by
    rw [ha₀ 0]
    refine congrArg (φ.app _) (Subtype.ext (Prod.ext ?_ rfl))
    exact congrArg ((column k).app _) (stdSimplex.ext _ _ fun i => hx₀)
  rw [comp_const, comp_const] at ha
  have hval : (q ≫ snd A K).app _ (φ.app _ ⟨_, hmem⟩) = topK := by
    rw [← he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ha, const_app]
    simp
  obtain ⟨l, hl₁, hl₂⟩ := hinit _ z hz hmem n a (SSet.const topK)
    (by rw [ha, comp_const]) he (by rw [hval, Category.comp_id]; rfl)
  exact ⟨l, hl₁, by rw [hl₂, comp_const]⟩

/-- A family given on the boundary of a simplex and on a subcomplex of the parameters extends,
when the values at the interval `(k, k)` over the first vertices of the new parameters are initial
in their fibres over `K`. -/
theorem exists_family_extension (hq : leftFibrations q) (b : (Δ[k] : SSet.{u}) ⟶ K)
    (hZ : 0 < k ∨ ∀ z : Z _⦋0⦌, z ∈ Z₀.obj (op ⦋0⦌))
    (uU : ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀ : SSet.{u}) ⟶ A)
    (fU : ((subdividedBoundary.{u} k).unionProd Z₀ : SSet.{u}) ⟶ E)
    (h₁ : fU ≫ q ≫ fst A K = lowGiven Z₀ k ≫ uU)
    (h₂ : fU ≫ q ≫ snd A K = Subcomplex.ι _ ≫ fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ b)
    (hinit : ∀ (n : ℕ) (z : Z _⦋n⦌), z ∉ Z₀.obj (op ⦋n⦌) →
      ∀ h : ((column k).app _ (stdSimplex.obj₀Equiv.symm 0),
          Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z) ∈
            ((subdividedBoundary.{u} k).unionProd Z₀).obj (op ⦋0⦌),
        IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (fU.app _ ⟨_, h⟩)) :
    ∃ (u : (Δ[k] : SSet.{u}) ⊗ Z ⟶ A) (f : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⊗ Z ⟶ E),
      Subcomplex.ι _ ≫ u = uU ∧ Subcomplex.ι _ ≫ f = fU ∧
        f ≫ q = lift (lowMap k ▷ Z ≫ u) (fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ b) := by
  obtain ⟨φ, hφU, hφ₁, hφ₂⟩ := exists_low_extension Z₀ hq b uU fU h₁ h₂
  obtain ⟨τ, hτ, hτq⟩ := exists_column_filling Z₀ b hZ φ hφ₂ fun n z hz h => by
    have h' : ((column k).app _ (stdSimplex.obj₀Equiv.symm 0),
        Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z) ∈
          ((subdividedBoundary.{u} k).unionProd Z₀).obj (op ⦋0⦌) := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases hZ with hk | hzz
      · exact Or.inr (column_zero_mem hk)
      · exact Or.inl (hzz _)
    rw [show φ.app _ ⟨_, h⟩ = fU.app _ ⟨_, h'⟩ from
      ConcreteCategory.congr_hom (NatTrans.congr_app hφU _) ⟨_, h'⟩]
    exact hinit n z hz h'
  let u := τ ≫ q ≫ fst A K
  have hu : ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀).ι ≫ u = uU := by
    rw [← Category.assoc, hτ, Category.assoc, hφ₁, ← Category.assoc, columnGiven_lowGivenFull,
      Category.id_comp]
  let L := lowBoundary.{u} k
  let v : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⊗ Z ⟶ A ⊗ K :=
    lift (lowMap k ▷ Z ≫ u) (fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ b)
  have hφv : φ ≫ q = (L.unionProd Z₀).ι ≫ v := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, hφ₁, Category.assoc, lift_fst, ← hu, ← Category.assoc, ← Category.assoc,
        lowGivenFull, Subcomplex.lift_ι]
      simp only [u, Category.assoc]
      rfl
    · rw [Category.assoc, hφ₂, Category.assoc, lift_snd]
  have hτv : τ ≫ q = (column k ▷ Z) ≫ v := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, ← comp_whiskerRight_assoc, column_lowMap,
        id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, hτq, Category.assoc, lift_snd, whiskerRight_fst_assoc,
        ← Category.assoc (column k), column_toSelf, const_comp, comp_const]
  have : Mono (column.{u} k ▷ Z) :=
    mono_of_mono_fac (show column k ▷ Z ≫ lowMap k ▷ Z = 𝟙 _ by
      rw [← comp_whiskerRight, column_lowMap, id_whiskerRight])
  obtain ⟨ψ, hψ₁, hψ₂, -⟩ := JoyalHorn.exists_glue (F := q) (L.unionProd Z₀) (column k ▷ Z) φ τ
    (fun d ⟨x, w⟩ hy => by
      obtain ⟨⟨d⟩⟩ := d
      have hx : (x, w) ∈
          ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).unionProd Z₀).obj (op ⦋d⦌) :=
        (Subcomplex.mem_unionProd_iff _ _ _).2
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).imp_right column_mem_lowBoundary)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) ⟨(x, w), hx⟩).symm)
    v hφv hτv
  have hcover : ∀ d x, x ∈ (L.unionProd Z₀ ⊔ Subcomplex.range (column k ▷ Z)).obj d := by
    rintro ⟨⟨d⟩⟩ ⟨z, w⟩
    by_cases hz : z ∈ L.obj (op ⦋d⦌)
    · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))
    refine Or.inr ⟨((lowMap k).app _ z, w), Prod.ext ?_ rfl⟩
    refine (eq_column_of_surjective z fun j => ?_).symm
    by_contra h
    exact hz ⟨j, fun i hi => h ⟨i, hi⟩⟩
  let c : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⊗ Z ⟶
      ((L.unionProd Z₀ ⊔ Subcomplex.range (column k ▷ Z) : Subcomplex _) : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) (fun d x _ => hcover d x)
  refine ⟨u, c ≫ ψ, hu, ?_, ?_⟩
  · rw [← hφU, ← hψ₁]
    ext d x
    exact congrArg (ψ.app d) (Subtype.ext rfl)
  · rw [Category.assoc, hψ₂, ← Category.assoc c]
    exact (congrArg (· ≫ v) (Subcomplex.lift_ι _ _)).trans (Category.id_comp v)

end SSet.Intervals
