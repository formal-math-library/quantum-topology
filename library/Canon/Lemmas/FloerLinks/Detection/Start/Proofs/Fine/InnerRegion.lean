/-
Lemmas only: the inner regions of a signed layout are products relative to their signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideSlope
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Parts

/-!
# The inner regions of a signed layout

Inside a two-sided set of cubes the roundings are the components of where the value of the set is
at least fifteen sixteenths.  The levels of the value between one and fifteen sixteenths are a
family of cuts as soon as a second function is transversal to them on its zeros.  So if in each
component above the lower level either signed part of the edge carries the loops, the same holds
above the upper level, and when the function has the signs of the faces there the inner regions
are products relative to their signs.

## Main results

* `FloerLinks.Lattice.exists_loop_change_base`
* `FloerLinks.Lattice.IsTwoSided.isProductRegion_signedLayout`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection (outerFaces mem_outerFaces IsCutFamily)
open scoped ContDiff unitInterval

namespace FloerLinks.Lattice

/-- If a path connected set carries the loops of a larger one at one of its points, it carries
them at each. -/
theorem exists_loop_change_base {X : Type*} [TopologicalSpace X] {A V : Set X} (hAV : A ⊆ V)
    (hA : IsPathConnected A) {o a : X} (ho : o ∈ A) (ha : a ∈ A)
    (h : ∀ p : Path o o, range p ⊆ V →
      ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ V)
    (p : Path a a) (hp : range p ⊆ V) :
    ∃ q : Path a a, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ V := by
  let γ : Path o a := (hA.joinedIn o ho a ha).somePath
  have hγ : ∀ t, γ t ∈ A := (hA.joinedIn o ho a ha).somePath_mem
  let γ' : Path (⟨o, hAV ho⟩ : V) ⟨a, hAV ha⟩ :=
    { toFun := fun t => ⟨γ t, hAV (hγ t)⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let p' : Path (⟨a, hAV ha⟩ : V) ⟨a, hAV ha⟩ :=
    { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  obtain ⟨q, hq, F, hF⟩ := h ((γ'.trans (p'.trans γ'.symm)).map continuous_subtype_val)
    (range_subset_iff.2 fun t => ((γ'.trans (p'.trans γ'.symm)) t).2)
  let q' : Path (⟨o, hAV ho⟩ : V) ⟨o, hAV ho⟩ :=
    { toFun := fun t => ⟨q t, hAV (hq ⟨t, rfl⟩)⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have h₁ : (γ'.trans (p'.trans γ'.symm)).Homotopic q' :=
    ⟨{ toFun := fun z => ⟨F z, hF ⟨z, rfl⟩⟩
       continuous_toFun := F.continuous.subtype_mk _
       map_zero_left := fun t => Subtype.ext (F.apply_zero t)
       map_one_left := fun t => Subtype.ext (F.apply_one t)
       prop' := fun r t ht => Subtype.ext (F.eq_fst r ht) }⟩
  obtain ⟨G⟩ : p'.Homotopic ((γ'.symm.trans q').trans γ') := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have e := Path.Homotopic.Quotient.eq.2 h₁
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e ⊢
    rw [← e]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  refine ⟨(γ.symm.trans q).trans γ, ?_,
    { toFun := fun z => (G z).1
      continuous_toFun := continuous_subtype_val.comp G.continuous
      map_zero_left := fun t => congrArg Subtype.val (G.apply_zero t)
      map_one_left := fun t => (congrArg Subtype.val (G.apply_one t)).trans ?_
      prop' := fun r t ht => congrArg Subtype.val (G.eq_fst r ht) }, ?_⟩
  · simp only [Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.2 hγ) hq) (range_subset_iff.2 hγ)
  · show ((γ'.symm.trans q').trans γ').map continuous_subtype_val t = _
    simp only [Path.map_trans]
    rfl
  · rintro _ ⟨z, rfl⟩
    exact (G z).2

variable {N : ℕ} {Q : Finset Vertex} {sg : Square → Bool} {c : Vertex} {y : Space}

namespace IsTwoSided

variable (hQ : IsTwoSided Q)

include hQ

/-- **The rounding of an inner region** is a component of where the value is at least fifteen
sixteenths, and its frontier is at the level. -/
theorem mem_roundedPart_iff_sideValue_of_mem (hc : c ∈ Q) :
    y ∈ roundedPart N 1 (↑(outerFaces Q) : Set Square) c ↔
      15 / 16 ≤ sideValue N 1 Q y ∧ SameRegion (↑(outerFaces Q) : Set Square) c (cubeOf N y) := by
  have hval := hQ.sectorValue_eq (N := N) one_pos le_rfl
    (isNear_nearestVertex (latticeCoords N y)) (octantOf N y)
  refine ⟨fun ⟨hr, h⟩ => ⟨?_, hr⟩, fun ⟨h, hr⟩ => ⟨hr, ?_⟩⟩
  · exact (if_pos ((mem_iff_of_sameRegion hr).1 hc) ▸ hval) ▸ h
  · exact (if_pos ((mem_iff_of_sameRegion hr).1 hc) ▸ hval).symm ▸ h

/-- The cube of a point with large value is in the set. -/
theorem cubeOf_mem_of_le_sideValue (h : 15 / 16 ≤ sideValue N 1 Q y) : cubeOf N y ∈ Q := by
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  by_contra hm
  have hval := hQ.sectorValue_eq (N := N) one_pos le_rfl hv (octantOf N y)
  rw [if_neg (show ¬octantCube (vertexNear N y) (octantOf N y) ∈ Q from hm)] at hval
  obtain ⟨a, ha, h8⟩ := exists_octantCube_eq_of_mem_closedCube (κ := 1) one_pos le_rfl hv
    (mem_closedCube_cubeOf N y)
  have hle : octantWeight (vertexNear N y) a (magnified N 1 (vertexNear N y) y) ≤
      sectorValue N 1 (↑(outerFaces Q) : Set Square) (vertexNear N y) a y :=
    Finset.single_le_sum (f := fun b => octantWeight (vertexNear N y) b
      (magnified N 1 (vertexNear N y) y)) (fun b _ => octantWeight_nonneg _ _ _) mem_sector_self
  rw [hQ.sectorValue_eq (N := N) one_pos le_rfl hv a, if_neg (ha ▸ hm)] at hle
  linarith

/-- A preconnected set of large value meeting the rounding of an inner region lies in it. -/
theorem subset_roundedPart_of_isPreconnected (hc : c ∈ Q) {S : Set Space}
    (hS : IsPreconnected S) (hV : ∀ x ∈ S, 15 / 16 ≤ sideValue N 1 Q x) {x : Space} (hx : x ∈ S)
    (hxc : x ∈ roundedPart N 1 (↑(outerFaces Q) : Set Square) c) :
    S ⊆ roundedPart N 1 (↑(outerFaces Q) : Set Square) c := by
  classical
  set rest : Set Space := ⋃ c' ∈ {c' ∈ (↑Q : Set Vertex) |
    ¬SameRegion (↑(outerFaces Q) : Set Square) c c'},
    roundedPart N 1 (↑(outerFaces Q) : Set Square) c'
  have hrest : IsClosed rest :=
    (Q.finite_toSet.subset fun c' hc' => hc'.1).isClosed_biUnion fun c' _ =>
      isClosed_roundedPart hQ.acute one_pos le_rfl
  have hcover : S ⊆ roundedPart N 1 (↑(outerFaces Q) : Set Square) c ∪ rest := fun z hz => by
    have hm := hQ.cubeOf_mem_of_le_sideValue (hV z hz)
    by_cases hr : SameRegion (↑(outerFaces Q) : Set Square) c (cubeOf N z)
    · exact Or.inl ((hQ.mem_roundedPart_iff_sideValue_of_mem hc).2 ⟨hV z hz, hr⟩)
    · exact Or.inr (mem_biUnion (show cubeOf N z ∈ {c' ∈ (↑Q : Set Vertex) | _} from ⟨hm, hr⟩)
        ((hQ.mem_roundedPart_iff_sideValue_of_mem hm).2 ⟨hV z hz, Relation.ReflTransGen.refl⟩))
  have hdis : S ∩ (roundedPart N 1 (↑(outerFaces Q) : Set Square) c ∩ rest) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨_, hz, hz'⟩ => ?_
    obtain ⟨c', hc', hz'⟩ := mem_iUnion₂.1 hz'
    exact hc'.2 (hz.1.trans hz'.1.symm)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _
    (isClosed_roundedPart hQ.acute one_pos le_rfl) hrest hcover hdis with h | h
  · exact h
  · exact absurd (show x ∈ S ∩ (_ ∩ rest) from ⟨hx, hxc, h hx⟩) (hdis ▸ notMem_empty x)

/-- The rounding of a region is path connected. -/
theorem isPathConnected_roundedPart (hN : 0 < N) (c : Vertex) :
    IsPathConnected (roundedPart N 1 (↑(outerFaces Q) : Set Square) c) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let back : ℝ × ℝ × ℝ → Space := fun p => !₂[p.2.1 / N, p.1 / N, p.2.2 / N]
  have hback : Continuous back := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  rw [roundedPart_eq_preimage one_pos le_rfl hQ.acute,
    show latticeCoords N ⁻¹' _ = back '' rounding 1 (↑(outerFaces Q) : Set Square)
        {c' | SameRegion (↑(outerFaces Q) : Set Square) c c'} from ?_]
  · exact (isPathConnected_rounding one_pos le_rfl hQ.acute (isRegion_sameRegion _ c) (c := c)
      Relation.ReflTransGen.refl fun _ h => h).image hback
  · refine Subset.antisymm (fun y hy => ⟨_, hy, ?_⟩) ?_
    · ext i
      fin_cases i <;> simp [back, latticeCoords, hN']
    · rintro y ⟨p, hp, rfl⟩
      have : latticeCoords N (back p) = p := by simp [latticeCoords, back, hN']
      rwa [mem_preimage, this]

/-- **The inner regions of a signed layout are products relative to their signs**, if a function
transversal to the levels of the value has the signs of the faces at fifteen sixteenths and its
parts at one sixteenth carry the loops. -/
theorem isProductRegion_signedLayout (hN : 0 < N) (hc : c ∈ Q) {T : Space → ℝ}
    (hT : ContDiff ℝ ∞ T)
    (hmixed : ∀ y, 0 < sideValue N 1 Q y → sideValue N 1 Q y < 1 → T y = 0 →
      ∃ w, fderiv ℝ (sideValue N 1 Q) y w = 0 ∧ fderiv ℝ T y w ≠ 0)
    (hpure : ∀ y, sideValue N 1 Q y = 15 / 16 →
      (IsPureAt N 1 (signedLayout Q sg) y true → 0 < T y) ∧
        (IsPureAt N 1 (signedLayout Q sg) y false → T y < 0))
    (hparts : ∀ (b : Bool) a, 1 / 16 - sideValue N 1 Q a ≤ 0 → ∃ A : Set Space,
      A ⊆ {x | 1 / 16 - sideValue N 1 Q x = 0 ∧ 0 ≤ (bif b then 1 else -1) * T x} ∧
      IsPathConnected A ∧
      (∀ x, 1 / 16 - sideValue N 1 Q x = 0 → 0 ≤ (bif b then 1 else -1) * T x →
        JoinedIn {x | 1 / 16 - sideValue N 1 Q x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | 1 / 16 - sideValue N 1 Q x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | 1 / 16 - sideValue N 1 Q x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧
          ∃ F : Path.Homotopy p q, range F ⊆ {x | 1 / 16 - sideValue N 1 Q x ≤ 0}) :
    IsProductRegion N (signedLayout Q sg) c := by
  set U := sideValue N 1 Q
  have hU : ContDiff ℝ ∞ U := contDiff_sideValue one_pos le_rfl
  obtain ⟨r, hr⟩ := exists_radius_sideValue_eq_zero (P := Q) hN one_pos le_rfl
  -- the levels from one to fifteen sixteenths
  set H : ℝ → Space → ℝ := fun t y => 1 / 16 + t * (14 / 16) - U y
  have hlevel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → 0 < U x ∧ U x < 1 := fun t ht x hx => by
    have e : 1 / 16 + t * (14 / 16) - U x = 0 := hx
    constructor <;> linarith [ht.1, ht.2]
  have hdH : ∀ t x, HasFDerivAt (H t) (-fderiv ℝ U x) x := fun t x =>
    ((hU.differentiable (by simp) x).hasFDerivAt).const_sub _
  have hfam : IsCutFamily H fun _ => T :=
    { contDiff_height := (contDiff_const.add (contDiff_fst.mul contDiff_const)).sub
        (hU.comp contDiff_snd)
      contDiff_sign := hT.comp contDiff_snd
      exists_compact := ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, fun t ht x hx => by
        show 0 < 1 / 16 + t * (14 / 16) - U x
        rw [show U x = 0 from hr x (by simpa using hx)]
        linarith [ht.1]⟩
      regular := fun t ht x hx => by
        rw [(hdH t x).fderiv, neg_ne_zero]
        exact hQ.fderiv_sideValue_ne_zero hN one_pos le_rfl (hlevel t ht x hx).1
          (hlevel t ht x hx).2
      transverse := fun t ht x hx hs => by
        obtain ⟨h0, h1⟩ := hlevel t ht x hx
        obtain ⟨v, hv⟩ :=
          DFunLike.ne_iff.1 (hQ.fderiv_sideValue_ne_zero hN one_pos le_rfl h0 h1)
        obtain ⟨w, hw, hw'⟩ := hmixed x h0 h1 hs
        rw [((hdH t x).prodMk (hT.differentiable (by simp) x).hasFDerivAt).fderiv]
        rintro ⟨α, β⟩
        refine ⟨(-α / fderiv ℝ U x v) • v +
          ((β - -α / fderiv ℝ U x v * fderiv ℝ T x v) / fderiv ℝ T x w) • w, ?_⟩
        have hv' : fderiv ℝ U x v ≠ 0 := hv
        simp only [ContinuousLinearMap.prod_apply, neg_apply, map_add, map_smul, hw]
        refine Prod.ext ?_ ?_
        · simp; field_simp
        · simp; field_simp; ring }
  have e0 : H 0 = fun y => 1 / 16 - U y := by funext y; simp [H]
  have hupper : ∀ {x}, 15 / 16 ≤ U x ↔ H 1 x ≤ 0 := fun {x} => by
    show _ ↔ 1 / 16 + 1 * (14 / 16) - U x ≤ 0
    constructor <;> intro h <;> linarith
  set R := roundedPart N 1 (↑(outerFaces Q) : Set Square) c
  have hRV : R ⊆ {x | H 1 x ≤ 0} := fun x hx =>
    hupper.1 ((hQ.mem_roundedPart_iff_sideValue_of_mem hc).1 hx).1
  have hRc : IsCompact R := (isCompact_closedBall (0 : Space) r).of_isClosed_subset
    (isClosed_roundedPart hQ.acute one_pos le_rfl) fun x hx => by
      by_contra hn
      have := ((hQ.mem_roundedPart_iff_sideValue_of_mem hc).1 hx).1
      rw [show sideValue N 1 Q x = 0 from hr x (by simpa using hn)] at this
      norm_num at this
  have hside : roundedSide N 1 (↑(outerFaces Q) : Set Square) c = Canon.toSphereThree '' R :=
    (hRc.image Canon.continuous_toSphereThree).isClosed.closure_eq
  have hfront : ∀ x, Canon.toSphereThree x ∈
      frontier (roundedSide N 1 (↑(outerFaces Q) : Set Square) c) ↔ x ∈ R ∧ H 1 x = 0 := fun x => by
    rw [toSphereThree_mem_frontier_roundedSide_iff hQ.acute one_pos le_rfl,
      mem_frontier_roundedPart_iff hN hQ.acute one_pos le_rfl]
    refine and_congr_right fun hx => ?_
    rw [hQ.sectorValue_eq one_pos le_rfl
      (show IsNear (vertexNear N x) (latticeCoords N x) from isNear_nearestVertex _) (octantOf N x),
      if_pos (show octantCube (vertexNear N x) (octantOf N x) ∈ Q from
        (mem_iff_of_sameRegion hx.1).1 hc)]
    show U x = 15 / 16 ↔ 1 / 16 + 1 * (14 / 16) - U x = 0
    constructor <;> intro h <;> linarith
  refine ⟨1, one_pos, le_rfl, fun b => ?_⟩
  obtain ⟨a₀, ha₀⟩ := (hQ.isPathConnected_roundedPart hN c).nonempty
  obtain ⟨A, hsub, hpc, hmax, hjoin, o, ho, hloop⟩ :=
    hfam.exists_part b (by rw [e0]; exact hparts b) a₀ (hRV ha₀)
  have hAR : A ⊆ R := fun x hx => by
    obtain ⟨γ, hγ⟩ := hjoin x hx
    exact hQ.subset_roundedPart_of_isPreconnected hc (isPreconnected_range γ.continuous)
      (fun z ⟨t, ht⟩ => ht ▸ hupper.2 (hγ t)) γ.source_mem_range ha₀ γ.target_mem_range
  have hin : ∀ x ∈ R, H 1 x = 0 → 0 ≤ (bif b then 1 else -1) * T x → x ∈ A := fun x hx h0 hs =>
    hmax x h0 hs (((hQ.isPathConnected_roundedPart hN c).joinedIn a₀ ha₀ x hx).mono hRV)
  refine ⟨Canon.toSphereThree '' A, ?_, hpc.image Canon.continuous_toSphereThree,
    fun y hy hp => ?_, fun y hy hp => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hfront x).2 ⟨hAR hx, (hsub hx).1⟩
  · obtain ⟨x, hx, e⟩ := hy
    obtain rfl := Canon.toSphereThree_injective e
    have h0 : 1 / 16 + 1 * (14 / 16) - U x = 0 := (hsub hx).1
    obtain ⟨h1, h2⟩ := hpure x (by linarith)
    have h3 := (hsub hx).2
    cases b <;> simp only [cond_false, cond_true] at h3
    · linarith [h1 hp]
    · linarith [h2 hp]
  · obtain ⟨hyR, h0⟩ := (hfront y).1 hy
    refine ⟨y, hin y hyR h0 ?_, rfl⟩
    have h0' : 1 / 16 + 1 * (14 / 16) - U y = 0 := h0
    obtain ⟨h1, h2⟩ := hpure y (by linarith)
    cases b <;> simp only [cond_false, cond_true]
    · linarith [h2 hp]
    · linarith [h1 hp]
  rintro _ ⟨a, ha, rfl⟩ p hp
  rw [sheets_signedLayout, hside] at hp
  have hofs : ContinuousOn Canon.ofSphereThree (Canon.toSphereThree '' R) :=
    Canon.contMDiffOn_ofSphereThree.continuousOn.mono fun _ ⟨x, _, e⟩ =>
      e ▸ Canon.toSphereThree_ne_northPole x
  obtain ⟨q, hq, F, hF⟩ := exists_loop_change_base (V := {x | H 1 x ≤ 0})
    (fun x hx => (hsub hx).1.le) hpc ho ha hloop
    ((p.map' (hofs.mono hp)).cast (Canon.ofSphereThree_toSphereThree a).symm
      (Canon.ofSphereThree_toSphereThree a).symm) (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx, e⟩ := hp ⟨t, rfl⟩
      show H 1 (Canon.ofSphereThree (p t)) ≤ 0
      rw [← e, Canon.ofSphereThree_toSphereThree]
      exact hRV hx)
  have hFR : range F ⊆ R := hQ.subset_roundedPart_of_isPreconnected hc
    (isPreconnected_range F.continuous) (fun z hz => hupper.2 (hF hz))
    (x := a) ⟨(1, 0), (F.apply_one 0).trans q.source⟩ (hAR ha)
  refine ⟨q.map Canon.continuous_toSphereThree, ?_,
    { toFun := fun z => Canon.toSphereThree (F z)
      continuous_toFun := Canon.continuous_toSphereThree.comp F.continuous
      map_zero_left := fun t => ?_
      map_one_left := fun t => congrArg Canon.toSphereThree (F.apply_one t)
      prop' := fun r t ht => ?_ }, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨q t, hq ⟨t, rfl⟩, rfl⟩
  · obtain ⟨x, -, e⟩ := hp ⟨t, rfl⟩
    show Canon.toSphereThree (F (0, t)) = p t
    rw [F.apply_zero]
    show Canon.toSphereThree (Canon.ofSphereThree (p t)) = p t
    rw [← e, Canon.ofSphereThree_toSphereThree]
  · obtain ⟨x, -, e⟩ := hp ⟨t, rfl⟩
    show Canon.toSphereThree (F (r, t)) = p t
    rw [F.eq_fst r ht]
    show Canon.toSphereThree (Canon.ofSphereThree (p t)) = p t
    rw [← e, Canon.ofSphereThree_toSphereThree]
  · rintro _ ⟨z, rfl⟩
    rw [sheets_signedLayout, hside]
    exact mem_image_of_mem _ (hFR ⟨z, rfl⟩)

end IsTwoSided

end FloerLinks.Lattice

end
