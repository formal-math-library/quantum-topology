/-
Surgery of a surface along framed discs whose curves cut it to a planar domain gives a disc.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressModel
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Canon.Lemmas.Surface.TypeCompact

/-!
# A compressed surface that is a slice disc

Let a proper surface `F` in a `4`-manifold carry disjoint tubes, and suppose that `F` with the
bands of the tubes removed is a planar surface with two boundary circles for each tube and one
more.  Then the compressed surface is a slice disc bounded by `F ∩ ∂M`: the planar surface is a
sphere with open discs removed, and the caps fill in all of them but one.

## Main results

* `TopManifold.Compression.isSliceDisc_compressed`: the compressed surface is a slice disc.
-/

open Set Metric Topology

namespace TopManifold.Compression

variable {M : Type*} [TopologicalSpace M] {F : Set M}

/-- A point of a surface inside one of its tubes is a planar point of the surface: there the
surface is the annulus `S¹ × ℝ`, a punctured plane. -/
theorem IsTube.isPlanarAt {f : OpenPartialHomeomorph Coords M} (hf : IsTube f F) {p : Coords}
    (hp : p ∈ tubeDomain) (hpF : f p ∈ F) : Surface.IsPlanarAt (⟨f p, hpF⟩ : F) := by
  classical
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      ((‖v‖⁻¹ • v, Real.log ‖v‖, (0 : ℝ)) : Coords) ∈ modelAnnulus := fun v hv =>
    ⟨norm_smul_inv_norm hv, rfl⟩
  have hdom : ∀ q : Coords, q ∈ modelAnnulus → q ∈ tubeDomain := fun q hq =>
    mem_tubeDomain_iff.2 (by rw [hq.1]; norm_num)
  have hF : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → f (‖v‖⁻¹ • v, Real.log ‖v‖, 0) ∈ F :=
    fun v hv => (hf.mem_iff _ (hdom _ (hmem v hv))).2 (hmem v hv)
  have hann : ∀ y : F, (y : M) ∈ f.target → f.symm y ∈ modelAnnulus := by
    intro y hy
    refine (hf.mem_iff _ (hf.source_eq ▸ f.map_target hy)).1 ?_
    rw [f.right_inv hy]
    exact y.2
  let ψ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun y => Real.exp (f.symm (y : M)).2.1 • (f.symm (y : M)).1
      invFun := fun v => if hv : v ≠ 0 then ⟨_, hF v hv⟩ else ⟨f p, hpF⟩
      source := Subtype.val ⁻¹' f.target
      target := {v | v ≠ 0}
      map_source' := fun y hy => by
        refine smul_ne_zero (Real.exp_pos _).ne' ?_
        exact norm_ne_zero_iff.1 (by rw [(hann y hy).1]; exact one_ne_zero)
      map_target' := fun v hv => by
        have hv' : v ≠ 0 := hv
        simp only [dif_pos hv']
        exact f.map_source (hf.source_eq.symm ▸ hdom _ (hmem v hv'))
      left_inv' := fun y hy => by
        obtain ⟨h1, h2⟩ := hann y hy
        set q := f.symm (y : M)
        have hne : Real.exp q.2.1 • q.1 ≠ 0 :=
          smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero))
        have hn : ‖Real.exp q.2.1 • q.1‖ = Real.exp q.2.1 := by
          rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [dif_pos hne]
        refine Subtype.ext ?_
        change f _ = (y : M)
        rw [hn, Real.log_exp, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul, ← h2]
        exact f.right_inv hy
      right_inv' := fun v hv => by
        have hv' : v ≠ 0 := hv
        rw [dif_pos hv']
        simp only
        rw [f.left_inv (hf.source_eq.symm ▸ hdom _ (hmem v hv'))]
        simp only
        rw [Real.exp_log (norm_pos_iff.2 hv'), smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hv'), one_smul]
      open_source := f.open_target.preimage continuous_subtype_val
      open_target := isOpen_ne
      continuousOn_toFun := by
        have h : ContinuousOn (fun y : F => f.symm (y : M)) (Subtype.val ⁻¹' f.target) :=
          f.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => hy
        exact ((Real.continuous_exp.comp_continuousOn
          (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn h)))).smul
            (continuous_fst.comp_continuousOn h)
      continuousOn_invFun := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        have hc : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) =>
            ((‖v‖⁻¹ • v, Real.log ‖v‖, (0 : ℝ)) : Coords)) {v | v ≠ 0} := by
          refine ContinuousOn.prodMk (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop)
            fun v hv => norm_ne_zero_iff.2 hv) continuousOn_id) (ContinuousOn.prodMk
              (ContinuousOn.log (by fun_prop) fun v hv => norm_ne_zero_iff.2 hv)
              continuousOn_const)
        refine (f.continuousOn.comp hc fun v hv => hf.source_eq.symm ▸ hdom _ (hmem v hv)).congr
          fun v hv => ?_
        have hv' : v ≠ 0 := hv
        simp [hv'] }
  exact ⟨ψ, f.map_source (hf.source_eq.symm ▸ hp)⟩

/-- A power `±1` of the circle extends to a norm preserving homeomorphism of the plane. -/
theorem exists_homeomorph_circlePlane_zpow (ε : ℤˣ) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2), (∀ v, ‖L v‖ = ‖v‖) ∧
      ∀ z : Circle, L (Surface.circlePlane z) = Surface.circlePlane (z ^ ((ε : ℤˣ) : ℤ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨Homeomorph.refl _, fun v => rfl, fun z => by simp⟩
  · let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[v 0, -v 1]
    have hr : ∀ v, r (r v) = v := fun v => by
      ext i
      fin_cases i <;> simp [r]
    have hc : Continuous r := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    refine ⟨⟨⟨r, r, hr, hr⟩, hc, hc⟩, fun v => ?_, fun z => ?_⟩
    · change ‖r v‖ = ‖v‖
      simp [r, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · ext i
      fin_cases i <;> simp [r, Surface.circlePlane]

variable {ι : Type*} {e : ι → OpenPartialHomeomorph Coords M}

/-- The sign `±1` of the two caps of a tube. -/
def capSign (b : Bool) : ℝ := bif b then 1 else -1

/-- The cap heights are `±1`. -/
theorem capSign_eq_or (b : Bool) : capSign b = 1 ∨ capSign b = -1 := by
  cases b <;> simp [capSign]

/-- The two caps of a tube have different heights. -/
theorem capSign_injective : Function.Injective capSign := by
  intro a b h
  cases a <;> cases b <;> simp [capSign] at h ⊢ <;> norm_num at h

/-- A cap point lies in the tube domain. -/
theorem capPoint_mem_tubeDomain {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) (b : Bool) :
    ((v, capSign b, (0 : ℝ)) : Coords) ∈ tubeDomain :=
  mem_tubeDomain_iff.2 (lt_of_le_of_lt hv one_lt_two)

/-- Cap points of disjoint tubes coincide only when all their parameters do. -/
theorem capPoint_inj (he : ∀ i, IsTube (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target) {i j : ι} {b c : Bool}
    {v w : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : e i (v, capSign b, 0) = e j (w, capSign c, 0)) : (i, b) = (j, c) ∧ v = w := by
  have hvs := (he i).source_eq.symm ▸ capPoint_mem_tubeDomain hv b
  have hws := (he j).source_eq.symm ▸ capPoint_mem_tubeDomain hw c
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hd hij) ((e i).map_source hvs) (h ▸ (e j).map_source hws)
  have h' := (e i).injOn hvs hws h
  simp only [Prod.mk.injEq, and_true] at h'
  exact ⟨Prod.ext rfl (capSign_injective h'.2), h'.1⟩

/-- A rim point of a cap lies on the surface off the bands. -/
theorem rim_mem (he : ∀ i, IsTube (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target) (i : ι) (b : Bool)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    e i (v, capSign b, 0) ∈ F \ ⋃ j, e j '' modelBand := by
  have hp : ((v, capSign b, (0 : ℝ)) : Coords) ∈ tubeDomain := capPoint_mem_tubeDomain hv.le b
  refine ⟨((he i).mem_iff _ hp).2 ⟨hv, rfl⟩, fun hm => ?_⟩
  obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 hm
  have hqT := modelSlab_subset_tubeDomain (modelBand_subset_modelSlab hq)
  obtain rfl : j = i := by
    by_contra hji
    exact Set.disjoint_left.1 (hd hji) ((e j).map_source ((he j).source_eq.symm ▸ hqT))
      (hqe ▸ (e i).map_source ((he i).source_eq.symm ▸ hp))
  obtain rfl := (e j).injOn ((he j).source_eq.symm ▸ hqT) ((he j).source_eq.symm ▸ hp) hqe
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := hq
  rcases capSign_eq_or b with h | h <;> simp [h] at h1 h2

/-- The rim of a cap consists of boundary points of the surface off the bands: it is approached
from inside the band. -/
theorem not_isPlanarAt_rim (he : ∀ i, IsTube (e i) F) (i : ι) (b : Bool)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hP : e i (v, capSign b, 0) ∈ F \ ⋃ j, e j '' modelBand) :
    ¬ Surface.IsPlanarAt (⟨_, hP⟩ : ↥(F \ ⋃ j, e j '' modelBand)) := by
  set A : Set F := Subtype.val ⁻¹' (F \ ⋃ j, e j '' modelBand) with hA
  let a : F := ⟨e i (v, capSign b, 0), hP.1⟩
  have haA : a ∈ A := hP
  have hpl : Surface.IsPlanarAt a :=
    (he i).isPlanarAt (capPoint_mem_tubeDomain hv.le b) hP.1
  -- the band accumulates at the rim
  have hcl : a ∈ closure Aᶜ := by
    let s : ℝ → ℝ := fun t => (1 - t) * capSign b
    have hs : ∀ t ∈ Ioo (0 : ℝ) 1, s t ∈ Ioo (-1 : ℝ) 1 := fun t ht => by
      rcases capSign_eq_or b with h | h <;> simp only [s, h] <;> constructor <;>
        linarith [ht.1, ht.2]
    have hsT : ∀ t : ℝ, ((v, s t, (0 : ℝ)) : Coords) ∈ tubeDomain := fun t =>
      mem_tubeDomain_iff.2 (show ‖v‖ < 2 by linarith)
    have hmF : ∀ t : ℝ, e i (v, s t, 0) ∈ F := fun t => by
      have hm : ((v, s t, (0 : ℝ)) : Coords) ∈ modelAnnulus := ⟨hv, rfl⟩
      exact ((he i).mem_iff (v, s t, 0) (hsT t)).2 hm
    let c : ℝ → F := fun t => ⟨e i (v, s t, 0), hmF t⟩
    have hc : Continuous c := by
      have h1 : Continuous fun t : ℝ => ((v, s t, (0 : ℝ)) : Coords) := by fun_prop
      exact Continuous.subtype_mk ((e i).continuousOn.comp_continuous h1 fun t =>
        (he i).source_eq.symm ▸ hsT t) _
    have hc0 : c 0 = a := by simp [c, a, s]
    have hband : MapsTo c (Ioo 0 1) Aᶜ := by
      intro t ht hm
      have hq : ((v, s t, (0 : ℝ)) : Coords) ∈ modelBand := ⟨hv, hs t ht, rfl⟩
      exact (mem_preimage.1 hm).2 (mem_iUnion.2 ⟨i, (v, s t, 0), hq, rfl⟩)
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    rw [← hc0]
    exact map_mem_closure hc h0 hband
  have hnot := Surface.not_isPlanarAt_of_mem_closure_compl haA hpl hcl
  let h : A ≃ₜ ↥(F \ ⋃ j, e j '' modelBand) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact fun hp => hnot ((Surface.isPlanarAt_homeomorph_iff h (x := ⟨a, haA⟩)).1 hp)

/-- A continuous family of cap points is continuous in the manifold. -/
theorem continuous_capPoint (he : ∀ i, IsTube (e i) F) (i : ι) (b : Bool) {X : Type*}
    [TopologicalSpace X] {g : X → EuclideanSpace ℝ (Fin 2)} (hg : Continuous g)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) : Continuous fun x => e i (g x, capSign b, 0) := by
  have h1 : Continuous fun x => ((g x, capSign b, (0 : ℝ)) : Coords) := by fun_prop
  exact (e i).continuousOn.comp_continuous h1 fun x =>
    (he i).source_eq.symm ▸ capPoint_mem_tubeDomain (hg1 x) b

/-- A tube does not meet the boundary of the ambient manifold. -/
theorem notMem_boundary_of_mem_slabs (he : ∀ i, IsTube (e i) F) {x : M} (hx : x ∈ slabs e) :
    x ∉ boundary 4 M := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  refine notMem_boundary_of_mem_source ((e i).symm.trans toEuclidean.toOpenPartialHomeomorph) ?_
  exact ⟨(e i).map_source ((he i).source_eq.symm ▸ modelSlab_subset_tubeDomain hp), trivial⟩

/-- Compression does not change the boundary circle. -/
theorem compressed_inter_boundary (he : ∀ i, IsTube (e i) F) :
    compressed e F ∩ boundary 4 M = F ∩ boundary 4 M := by
  ext x
  exact and_congr_left fun hb =>
    mem_compressed_iff_of_notMem_slabs fun h => notMem_boundary_of_mem_slabs he h hb

/-- **Compression to a disc.**  If a proper surface `F` has disjoint tubes and the surface with
the bands removed is planar, with two boundary circles for each tube and one more, then the
compressed surface is a slice disc bounded by the points of `F` in the boundary of the ambient
manifold. -/
theorem isSliceDisc_compressed [T2Space M] [Finite ι] (he : ∀ i, IsTube (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hF : IsProperSubmanifold 4 2 F)
    (hP : Surface.IsOfType ↥(F \ ⋃ i, e i '' modelBand) 0 (2 * Nat.card ι + 1) 0) :
    IsSliceDisc (compressed e F) (F ∩ boundary 4 M) := by
  classical
  set k := 2 * Nat.card ι
  set P : Set M := F \ ⋃ i, e i '' modelBand with hPdef
  have hcard : Nat.card (ι × Bool) = k := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  let q : Fin k ≃ ι × Bool := (Finite.equivFinOfCardEq hcard).symm
  -- the planar surface with its cap rims marked
  let γ : Fin k → Circle → P := fun j z =>
    ⟨_, rim_mem he hd (q j).1 (q j).2 (Surface.norm_circlePlane z)⟩
  have hγc : ∀ j, Continuous (γ j) := fun j =>
    (continuous_capPoint he (q j).1 (q j).2 Surface.continuous_circlePlane fun z =>
      (Surface.norm_circlePlane z).le).subtype_mk _
  have hγinj : ∀ {i j z w}, γ i z = γ j w → i = j ∧ z = w := fun {i j z w} h => by
    obtain ⟨h1, h2⟩ := capPoint_inj he hd (Surface.norm_circlePlane z).le
      (Surface.norm_circlePlane w).le (Subtype.ext_iff.1 h)
    exact ⟨q.injective h1, Surface.injective_circlePlane h2⟩
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hij (hγinj hw).1.symm
  obtain ⟨E, -, hE, hEd, -⟩ := id hP
  obtain ⟨H, ε, hH⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles (k := k) (m := 1)
    hP hγc (fun j z w h => (hγinj h).2)
    (fun j z => not_isPlanarAt_rim he _ _ (Surface.norm_circlePlane z) _) hγd
    (M := Surface.standard 0) ⟨Homeomorph.refl _⟩ hE hEd
  choose L hLn hL using fun j => exists_homeomorph_circlePlane_zpow (ε j)
  set l : Fin (k + 1) := Fin.natAdd k 0 with hl
  -- the sphere with one disc removed
  set Y : Set (Surface.standard 0) := (E l '' ball 0 1)ᶜ with hY
  have hYt : Surface.IsOfType Y 0 1 0 := by
    refine ⟨fun _ => E l, ∅, fun _ => hE l, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => by simp, rfl, ⟨Homeomorph.setCongr ?_⟩⟩
    rw [hY, Finset.coe_empty, union_empty, iUnion_const]
  obtain ⟨c⟩ := hYt.nonempty_homeomorph_closedBall
  have hcast : ∀ j : Fin k, Fin.castAdd 1 j ≠ l := fun j h => by
    have := congrArg Fin.val h
    simp [hl] at this
    omega
  have hDY : ∀ (j : Fin k) {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ 1 →
      E (Fin.castAdd 1 j) v ∈ Y := fun j v hv hm => by
    obtain ⟨w, hw, hwv⟩ := hm
    exact Set.disjoint_left.1 (hEd (hcast j)) ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
      ⟨w, ball_subset_closedBall hw, hwv⟩
  have hHY : ∀ x : P, (H x : Surface.standard 0) ∈ Y := fun x hm =>
    (H x).2 (mem_iUnion.2 ⟨l, hm⟩)
  have hball : ∀ j : Fin k, ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := fun j v => mem_closedBall_zero_iff.1 v.2
  have hLb : ∀ (j : Fin k) (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ‖L j v‖ ≤ 1 := fun j v => (hLn j v).trans_le (hball j v)
  have hcap : ∀ (j : Fin k) (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      e (q j).1 (L j v, capSign (q j).2, 0) ∈ compressed e F := fun j v => by
    have hq : ((L j v, capSign (q j).2, (0 : ℝ)) : Coords) ∈ modelCaps :=
      ⟨hLb j v, capSign_eq_or (q j).2, rfl⟩
    exact mem_union_right _
      (mem_iUnion_of_mem (q j).1 (mem_image_of_mem (e (q j).1) hq))
  -- one parameter space over both
  let π₁ : P ⊕ Fin k × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Y :=
    Sum.elim (fun x => ⟨H x, hHY x⟩) fun a => ⟨_, hDY a.1 (hball a.1 a.2)⟩
  let π₂ : P ⊕ Fin k × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → compressed e F :=
    Sum.elim (fun x => ⟨x, Or.inl x.2⟩) fun a => ⟨_, hcap a.1 a.2⟩
  have hπ₁c : Continuous π₁ := by
    refine Continuous.sumElim ((continuous_subtype_val.comp H.continuous).subtype_mk _)
      (Continuous.subtype_mk ?_ _)
    exact (continuous_prod_of_discrete_left.2 fun j =>
      (hE (Fin.castAdd 1 j)).continuous.comp continuous_subtype_val)
  have hπ₂c : Continuous π₂ := by
    refine Continuous.sumElim (continuous_subtype_val.subtype_mk _) (Continuous.subtype_mk ?_ _)
    exact continuous_prod_of_discrete_left.2 fun j =>
      continuous_capPoint he (q j).1 (q j).2 ((L j).continuous.comp continuous_subtype_val)
        (hLb j)
  have hπ₂s : Function.Surjective π₂ := by
    rintro ⟨y, hy | hy⟩
    · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
    · obtain ⟨i, ⟨v, s, t⟩, ⟨hv, hs, ht⟩, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨b, rfl⟩ : ∃ b, capSign b = s := hs.elim (fun h => ⟨true, h.symm⟩)
        fun h => ⟨false, h.symm⟩
      obtain ⟨j, hj⟩ := q.surjective (i, b)
      refine ⟨Sum.inr (j, ⟨(L j).symm v, mem_closedBall_zero_iff.2 ?_⟩), Subtype.ext ?_⟩
      · rw [← hLn j, Homeomorph.apply_symm_apply]
        exact hv
      · change e (q j).1 (L j ((L j).symm v), capSign (q j).2, 0) = e i (v, capSign b, t)
        rw [Homeomorph.apply_symm_apply, hj, show t = 0 from ht]
  have hπ₁s : Function.Surjective π₁ := by
    rintro ⟨y, hy⟩
    by_cases hyd : y ∈ ⋃ j, E j '' ball 0 1
    · obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hyd
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := j.addCases (motive := fun j =>
          (∃ i, Fin.castAdd 1 i = j) ∨ ∃ i : Fin 1, Fin.natAdd k i = j)
          (fun i => Or.inl ⟨i, rfl⟩) fun i => Or.inr ⟨i, rfl⟩
      · exact ⟨Sum.inr (i, ⟨v, ball_subset_closedBall hv⟩), rfl⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        exact absurd ⟨v, hv, rfl⟩ hy
    · exact ⟨Sum.inl (H.symm ⟨y, hyd⟩), by simp [π₁]⟩
  -- a glued pair: a point of the planar surface and a rim point of a disc
  have hrim : ∀ (x : P) (j : Fin k) (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ((H x : Surface.standard 0) = E (Fin.castAdd 1 j) v ↔
        (x : M) = e (q j).1 (L j v, capSign (q j).2, 0)) := by
    intro x j v
    have key : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 →
        ∃ u : P, (H u : Surface.standard 0) = E (Fin.castAdd 1 j) v ∧
          (u : M) = e (q j).1 (L j v, capSign (q j).2, 0) := by
      intro hv
      obtain ⟨w, hw⟩ : ∃ w : Circle, Surface.circlePlane w = v := by
        refine ⟨⟨⟨(v : EuclideanSpace ℝ (Fin 2)) 0, (v : EuclideanSpace ℝ (Fin 2)) 1⟩,
          mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · refine Eq.trans ?_ hv
          rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [sq_abs]
        · ext i
          fin_cases i <;> rfl
      refine ⟨γ j (w ^ ((ε j : ℤˣ) : ℤ)), ?_, ?_⟩
      · rw [hH, ← zpow_mul, ← hw]
        rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
      · change e _ _ = e _ _
        rw [← hL, hw]
    constructor
    · intro h
      have hv : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        refine le_antisymm (hball j v) (not_lt.1 fun hlt => (H x).2 (mem_iUnion.2 ?_))
        exact ⟨_, v, mem_ball_zero_iff.2 hlt, h.symm⟩
      obtain ⟨u, hu1, hu2⟩ := key hv
      rwa [H.injective (Subtype.ext (h.trans hu1.symm))]
    · intro h
      have hT := capPoint_mem_tubeDomain (hLb j v) (q j).2
      have hv := (((he (q j).1).mem_iff _ hT).1 (h ▸ x.2.1)).1
      rw [hLn j] at hv
      obtain ⟨u, hu1, hu2⟩ := key hv
      rwa [show x = u from Subtype.ext (h.trans hu2.symm)]
  have hfib : ∀ a b, π₁ a = π₁ b ↔ π₂ a = π₂ b := by
    rintro (x | ⟨i, v⟩) (y | ⟨j, w⟩)
    · constructor
      · intro h
        have hxy : x = y := H.injective (Subtype.ext (congrArg (fun u : Y => u.1) h))
        rw [hxy]
      · intro h
        have hxy : x = y := Subtype.ext (congrArg (fun u : compressed e F => u.1) h)
        rw [hxy]
    · exact ⟨fun h => Subtype.ext ((hrim x j w).1 (congrArg (fun u : Y => u.1) h)),
        fun h => Subtype.ext ((hrim x j w).2 (congrArg (fun u : compressed e F => u.1) h))⟩
    · exact ⟨fun h => Subtype.ext ((hrim y i v).1 (congrArg (fun u : Y => u.1) h).symm).symm,
        fun h => Subtype.ext
          ((hrim y i v).2 (congrArg (fun u : compressed e F => u.1) h).symm).symm⟩
    · simp only [π₁, π₂, Sum.elim_inr, Subtype.mk.injEq]
      constructor
      · intro h
        obtain rfl : i = j := by
          by_contra hij
          have h1 : E (Fin.castAdd 1 i) v ∈ E (Fin.castAdd 1 i) '' closedBall 0 1 := ⟨v, v.2, rfl⟩
          exact Set.disjoint_left.1 (hEd fun h' => hij (Fin.castAdd_injective k 1 h')) h1
            ⟨w, w.2, h.symm⟩
        rw [Subtype.ext ((hE _).injective h)]
      · intro h
        obtain ⟨h1, h2⟩ := capPoint_inj he hd (hLb i v) (hLb j w) h
        obtain rfl := q.injective h1
        rw [Subtype.ext ((L i).injective h2)]
  have : CompactSpace P :=
    Surface.IsOfType.compactSpace hP
  obtain ⟨G, -⟩ := Surface.exists_homeomorph_of_fibres_eq hπ₁c hπ₁s hπ₂c hπ₂s hfib
  have hslice : IsSliceDisc (compressed e F) ((fun p => (((c.symm.trans G) p : compressed e F) : M))
      '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}) :=
    ⟨isProperSubmanifold_compressed he hd hF, c.symm.trans G, rfl⟩
  rw [← compressed_inter_boundary he, ← hslice.boundary_eq_inter_boundary]
  exact hslice

end TopManifold.Compression
