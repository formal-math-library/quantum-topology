/-
The fundamental group of the connected sum of a surface and a torus without a point.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.PartGroup
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.SlitTorus

/-!
# The connected sum of a surface and a torus

The fundamental group of `Σ# ∖ {w}` is the free product of that of `Σ ∖ {z}` and a free group on the two
loops along the factors of the torus.
-/

open Set Topology FundamentalGroup

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

variable {Y : Type*} {b : ℂ × ℝ → Y} {U : Set Y} {J : Set ℝ}

/-- The torus without two points in the middle of the thickened torus. -/
def level (hJ : 1 / 2 ∈ J) : C(grid, torusPart J) where
  toFun p := ⟨(p, (torusBall 0).2), fun h => p.2.1 ((congrArg Prod.fst h).trans (by simp [torusBall])),
    p.2.2, by rw [coe_torusBall_snd]; simpa using hJ⟩
  continuous_toFun := by fun_prop

/-- The point of the ball that is glued to `(i, i)`. -/
def ballPoint : ℂ × ℝ := evert (⟨1, 1⟩, 0)

theorem ballPoint_ne : ballPoint ≠ 0 :=
  evert_ne_zero fun h => one_ne_zero (congrArg (fun x : ℂ × ℝ => x.1.re) h)

theorem ballPoint_mem (h : Fits b U J) (hJ : 1 / 2 ∈ J) : b ballPoint ∈ U :=
  (h.mem_iff (x := (⟨1, 1⟩, 0)) fun h => one_ne_zero (congrArg (fun x : ℂ × ℝ => x.1.re) h)).2
    (by rw [coe_torusBall_snd]; simpa using hJ)

variable [TopologicalSpace Y]

variable (b U) in
/-- The torus without two points in a part of the connected sum. -/
def gridInclusion (hJ : 1 / 2 ∈ J) : C(grid, part b U J) :=
  (torusInclusion b U J).comp (level hJ)

/-- The base point near the ball. -/
def nearBall (hb : IsOpenEmbedding b) (h : Fits b U J) (hJ : 1 / 2 ∈ J) : ↥(U \ {b 0}) :=
  ⟨b ballPoint, ballPoint_mem h hJ, hb.injective.ne ballPoint_ne⟩

variable [T1Space Y]

theorem gridInclusion_gridBase (hb : IsOpenEmbedding b) (h : Fits b U J) (hJ : 1 / 2 ∈ J) :
    gridInclusion b U hJ gridBase = inclusion b U J (nearBall hb h hJ) :=
  Subtype.ext (inl_evert hb (x := (⟨1, 1⟩, 0))
    fun h => one_ne_zero (congrArg (fun x : ℂ × ℝ => x.1.re) h)).symm

/-- The piece of the torus without a slit. -/
def slitLevel : C(↥slitᶜ, torusPart {1 / 2}) where
  toFun p := ⟨(p, (torusBall 0).2), fun h => p.2 (by
      rw [show p.1 = 1 from (congrArg Prod.fst h).trans (by simp [torusBall])]
      exact ⟨rfl, by simp⟩), fun h => p.2 (by
      rw [show p.1 = -1 from h]
      exact ⟨rfl, by simp⟩), by rw [coe_torusBall_snd]; simp⟩
  continuous_toFun := by fun_prop

/-- A point of the middle level. -/
theorem snd_eq_of_mem {q : (Circle × Circle) × unitInterval} (h : (q.2 : ℝ) ∈ ({1 / 2} : Set ℝ)) :
    q.2 = (torusBall 0).2 :=
  Subtype.ext (by rw [coe_torusBall_snd]; simpa using h)

theorem mem_range_slitLevel (q : torusPart {1 / 2}) : q ∈ range slitLevel ↔ q.1.1 ∉ slit := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2
  · intro h
    exact ⟨⟨q.1.1, h⟩, Subtype.ext (Prod.ext rfl (snd_eq_of_mem q.2.2.2).symm)⟩

theorem isOpenEmbedding_slitLevel : IsOpenEmbedding slitLevel := by
  refine ⟨.of_comp (map_continuous _) (g := fun q : torusPart {1 / 2} => q.1.1) (by fun_prop)
    .subtypeVal, ?_⟩
  have : range slitLevel = (fun q : torusPart {1 / 2} => q.1.1) ⁻¹' slitᶜ := by
    ext q
    exact mem_range_slitLevel q
  rw [this]
  exact isClosed_slit.isOpen_compl.preimage (by fun_prop)

theorem isSimplyConnected_slitLevel :
    IsSimplyConnected {x : ℂ × ℝ | ∃ p, (slitLevel p).1 = torusBall x} := by
  have : {x : ℂ × ℝ | ∃ p, (slitLevel p).1 = torusBall x} =
      (fun z : ℂ => (z, (0 : ℝ))) '' {z | ¬(z.re = z.im ∧ z.re ≤ 0)} := by
    ext x
    constructor
    · rintro ⟨p, hp⟩
      have h2 : x.2 = 0 := by
        have h3 := congrArg (fun q : (Circle × Circle) × unitInterval => (q.2 : ℝ)) hp
        have h4 : ((torusBall 0).2 : ℝ) = (torusBall x).2 := h3
        rw [coe_torusBall_snd, coe_torusBall_snd] at h4
        have h5 : Real.arctan x.2 / (2 * Real.pi) = 0 := by simpa using h4.symm
        simpa [Real.pi_ne_zero] using h5
      refine ⟨x.1, fun hx => p.2 ?_, Prod.ext rfl h2.symm⟩
      rw [show p.1 = squareChart x.1 from congrArg Prod.fst hp]
      exact (squareChart_mem_slit _).2 hx
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨squareChart z, fun h => hz ((squareChart_mem_slit z).1 h)⟩, rfl⟩
  have he : IsEmbedding fun z : ℂ => (z, (0 : ℝ)) :=
    (Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop))
  rw [this, he.isSimplyConnected_image]
  exact isSimplyConnected_of_starConvex starConvex_ray_compl fun h => by
    have := h.2
    norm_num at this

theorem mem_range_torusBall_of_slit {q : torusPart {1 / 2}} (h : q ∉ range slitLevel) :
    q.1 ∈ range torusBall := by
  rw [mem_range_slitLevel, not_not] at h
  have h1 : q.1.1.1 ≠ -1 := fun h' => q.2.2.1 (Prod.ext h' (h.1.symm.trans h'))
  obtain ⟨z, hz⟩ := (mem_range_squareChart q.1.1).2 ⟨h1, h.1 ▸ h1⟩
  exact ⟨(z, 0), Prod.ext hz (snd_eq_of_mem q.2.2.2).symm⟩

/-- The class in a part of the connected sum of a loop in the torus without two points. -/
def gridClass (hb : IsOpenEmbedding b) (h : Fits b U J) (hJ : 1 / 2 ∈ J) :
    FundamentalGroup grid gridBase →* FundamentalGroup _ (inclusion b U J (nearBall hb h hJ)) :=
  mapOfEq (gridInclusion b U hJ) (gridInclusion_gridBase hb h hJ)

theorem mapOfEq_fromPath {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X, X'))
    {x : X} {x' : X'} (h : f x = x') (l : Path x x) :
    mapOfEq f h (fromPath (.mk l)) = fromPath (.mk ((l.map f.continuous).cast h.symm h.symm)) := by
  rw [mapOfEq_apply]
  rfl

theorem mem_slit_compl : (∀ x, (x, corner) ∈ slitᶜ) ∧ ∀ y, (corner, y) ∈ slitᶜ := by
  have h1 : ¬(corner : ℂ).im ≤ 0 := by rw [coe_corner, Complex.I_im]; norm_num
  exact ⟨fun x h => h1 (by rw [← show x = corner from h.1]; exact h.2), fun y h => h1 h.2⟩

/-- **The fundamental group of `Σ# ∖ {w}`.**  A homomorphism from it is the same as one from the group
of `Σ ∖ {z}` and the values at the two loops along the factors of the torus. -/
theorem existsUnique_monoidHom_surface (hb : IsOpenEmbedding b) (h : Fits b U {1 / 2})
    [PathConnectedSpace ↥(U \ {b 0})] {H : Type*} [Group H]
    (f : FundamentalGroup _ (nearBall hb h rfl) →* H) (x y : H) :
    ∃! k : FundamentalGroup _ (inclusion b U {1 / 2} (nearBall hb h rfl)) →* H,
      k.comp (FundamentalGroup.map (inclusion b U {1 / 2}) (nearBall hb h rfl)) = f ∧
        k (gridClass hb h rfl (fromPath (.mk rowLoop))) = x ∧
        k (gridClass hb h rfl (fromPath (.mk columnLoop))) = y := by
  obtain ⟨hr, hc⟩ := mem_slit_compl
  have h1 : (-1 : Circle × Circle) ∈ slit := ⟨rfl, by simp⟩
  have hd : ∀ p ∈ slit, (p.1 : ℂ).re = (p.2 : ℂ).re := fun p hp => by rw [hp.1]
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_mulEquiv_compl h1 hd isSimplyConnected_square_diff_slit hr hc
  have : PathConnectedSpace ↥slitᶜ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl h1 hd isSimplyConnected_square_diff_slit)
  have hac : (torusInclusion b U {1 / 2}).comp slitLevel ⟨(corner, corner), hr corner⟩ =
      inclusion b U {1 / 2} (nearBall hb h rfl) := gridInclusion_gridBase hb h rfl
  have key : ∀ k : FundamentalGroup _ (inclusion b U {1 / 2} (nearBall hb h rfl)) →* H,
      k.comp (mapOfEq ((torusInclusion b U {1 / 2}).comp slitLevel) hac) =
        (FreeGroup.lift ![x, y]).comp ψ.toMonoidHom ↔
      k (gridClass hb h rfl (fromPath (.mk rowLoop))) = x ∧
        k (gridClass hb h rfl (fromPath (.mk columnLoop))) = y := by
    intro k
    have e1 : mapOfEq ((torusInclusion b U {1 / 2}).comp slitLevel) hac
        (fromPath (.mk (rowLoopIn hr))) = gridClass hb h rfl (fromPath (.mk rowLoop)) := by
      refine (mapOfEq_fromPath _ hac _).trans (.trans ?_
        (mapOfEq_fromPath _ (gridInclusion_gridBase hb h rfl) _).symm)
      exact congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => rfl))
    have e2 : mapOfEq ((torusInclusion b U {1 / 2}).comp slitLevel) hac
        (fromPath (.mk (columnLoopIn hc))) = gridClass hb h rfl (fromPath (.mk columnLoop)) := by
      refine (mapOfEq_fromPath _ hac _).trans (.trans ?_
        (mapOfEq_fromPath _ (gridInclusion_gridBase hb h rfl) _).symm)
      exact congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => rfl))
    rw [← e1, ← e2]
    constructor
    · intro hk
      refine ⟨(DFunLike.congr_fun hk _).trans ?_, (DFunLike.congr_fun hk _).trans ?_⟩
      · exact (congrArg (FreeGroup.lift ![x, y]) hψ1).trans (by simp)
      · exact (congrArg (FreeGroup.lift ![x, y]) hψ2).trans (by simp)
    · rintro ⟨hx, hy⟩
      have hext : (k.comp (mapOfEq ((torusInclusion b U {1 / 2}).comp slitLevel) hac)).comp
          ψ.symm.toMonoidHom = FreeGroup.lift ![x, y] := by
        refine FreeGroup.ext_hom _ _ fun i => ?_
        fin_cases i
        · show k (mapOfEq _ hac (ψ.symm (.of 0))) = FreeGroup.lift ![x, y] (.of 0)
          rw [ψ.symm_apply_eq.2 hψ1.symm, hx, FreeGroup.lift_apply_of]
          rfl
        · show k (mapOfEq _ hac (ψ.symm (.of 1))) = FreeGroup.lift ![x, y] (.of 1)
          rw [ψ.symm_apply_eq.2 hψ2.symm, hy, FreeGroup.lift_apply_of]
          rfl
      rw [← hext]
      exact MonoidHom.ext fun p => congrArg _ (ψ.symm_apply_apply p).symm
  obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := existsUnique_monoidHom_part hb h isOpenEmbedding_slitLevel
    (fun _ => mem_range_torusBall_of_slit) isSimplyConnected_slitLevel hac f
    ((FreeGroup.lift ![x, y]).comp ψ.toMonoidHom)
  exact ⟨k, ⟨hk1, (key k).1 hk2⟩, fun k' hk' => hk k' ⟨hk'.1, (key k').2 hk'.2⟩⟩

end FurtherTheory.LagrangianFloer.TorusSum

end
