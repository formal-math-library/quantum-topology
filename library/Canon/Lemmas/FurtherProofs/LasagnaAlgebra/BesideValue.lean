/-
The value of a parted coned surface of two points.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.BesideLevels
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.PartedSurface
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Steps

/-!
# Values of parted surfaces

When the two points of a parted surface have one height, its value is the product of the values of
its two sides, with no sign when the left point ranks first.

## Main definitions and results

* `IsParted.sideMul`: the product at a level;
* `IsParted.exists_value_eq`: the value.
-/

open Set Metric
open scoped ContDiff
open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem FloerLinks

noncomputable section

namespace FurtherProofs.LasagnaAlgebra.IsParted

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X : ConedSurface P Bool} (hX : IsParted X) {k : Type} [Field k] {A : SpaceTheory k}
  (S : LasagnaMachine.SplitProduct A) {Bp : LasagnaMachine.BallProduct A}

section Levels

variable {J : Finset Bool} {Js : Bool → Finset Unit} (hJ : ∀ b, Js b = sideSet J b) {q : P × ℝ}

omit [FiniteDimensional ℝ P] in
theorem mem_sides {b : Bool} {x : R3} (h : (q, x) ∈ ((hX.side b).familyOf (Js b)).carrier) :
    0 < sideCoord b x :=
  h.1.2

include hJ

theorem isUnion_sides : (X.familyOf J).IsUnion ((hX.side false).familyOf (Js false))
    ((hX.side true).familyOf (Js true)) (X.familyDom J) := by
  rw [hJ, hJ]
  exact hX.isUnion_family J

/-- A level of the surface is one of each side. -/
theorem isLevel_side (h : X.toCapped.IsLevel J q) (b : Bool) :
    (hX.side b).toCapped.IsLevel (Js b) q := by
  have hU := hX.isUnion_sides hJ
  have hq : q ∈ X.familyDom J := h.mem
  cases b
  · exact ⟨hU.subset.2.1 hq, isRegular_fst hU hq h.isRegular⟩
  · exact ⟨hU.subset.2.2 hq, isRegular_fst hU.symm hq h.isRegular⟩

omit [FiniteDimensional ℝ P] hJ in
theorem link_side {b : Bool} (hs : (hX.side b).toCapped.IsLevel (Js b) q) {x : R3}
    (hx : x ∈ ((hX.side b).toCapped.link hs).2.carrier) : 0 < sideCoord b x :=
  ((Set.ext_iff.1 ((hX.side b).toCapped.isLevelLink_link hs).1 x).1 hx).1.2

omit [FiniteDimensional ℝ P] hJ in
theorem isSeparated_link (hs : ∀ b, (hX.side b).toCapped.IsLevel (Js b) q) :
    IsSeparated ((hX.side false).toCapped.link (hs false))
      ((hX.side true).toCapped.link (hs true)) :=
  ⟨0, fun _ hx => neg_pos.1 (by simpa [sideCoord] using hX.link_side (hs false) hx),
    fun _ hx => by simpa [sideCoord] using hX.link_side (hs true) hx⟩

theorem isLevelLink_join (h : X.toCapped.IsLevel J q) {L K : SpaceLink}
    (hL : ((hX.side false).familyOf (Js false)).IsLevelLink q L)
    (hK : ((hX.side true).familyOf (Js true)).IsLevelLink q K) (hd : IsSeparated L K) :
    (X.familyOf J).IsLevelLink q (L.join K hd) :=
  (hX.isUnion_sides hJ).isLevelLink_append h.mem (hX.isLevel_side hJ h false).isRegular
    (hX.isLevel_side hJ h true).isRegular hL hK hd.disjoint

variable (h : X.toCapped.IsLevel J q) (hs : ∀ b, (hX.side b).toCapped.IsLevel (Js b) q)

/-- The product of classes of the sides at a level. -/
def sideMul {a b c : ℤ} (e : a + b = c) :
    A.space ((hX.side false).toCapped.link (hs false)) a →ₗ[k]
      A.space ((hX.side true).toCapped.link (hs true)) b →ₗ[k]
        A.space (X.toCapped.link h) c :=
  (S.mul (hX.isSeparated_link hs) e).compr₂
    (A.relabel h.isRegular
      (hX.isLevelLink_join hJ h ((hX.side false).toCapped.isLevelLink_link (hs false))
        ((hX.side true).toCapped.isLevelLink_link (hs true)) (hX.isSeparated_link hs))
      (X.toCapped.isLevelLink_link h) c)

/-- The product in other parametrisations of the sides. -/
theorem sideMul_relabel {L K : SpaceLink}
    (hL : ((hX.side false).familyOf (Js false)).IsLevelLink q L)
    (hK : ((hX.side true).familyOf (Js true)).IsLevelLink q K) (hd : IsSeparated L K)
    {a b c : ℤ} (e : a + b = c) (x : A.space L a) (y : A.space K b) :
    hX.sideMul S hJ h hs e
        (A.relabel (hs false).isRegular hL ((hX.side false).toCapped.isLevelLink_link (hs false)) a x)
        (A.relabel (hs true).isRegular hK ((hX.side true).toCapped.isLevelLink_link (hs true)) b y) =
      A.relabel h.isRegular (hX.isLevelLink_join hJ h hL hK hd) (X.toCapped.isLevelLink_link h) c
        (S.mul hd e x y) := by
  have hU := hX.isUnion_sides hJ
  have key := pathMap_beside (P := S) hU (γ := fun _ => q) (fun _ => h.mem)
    (fun _ _ hx => by simpa [sideCoord] using hX.mem_sides hx)
    (fun _ _ hx => by simpa [sideCoord] using hX.mem_sides hx)
    h.isRegular.isTransversal_const (hs false).isRegular.isTransversal_const
    (hs true).isRegular.isTransversal_const rfl rfl h.isRegular h.isRegular hL
    ((hX.side false).toCapped.isLevelLink_link (hs false)) hK
    ((hX.side true).toCapped.isLevelLink_link (hs true)) (X.toCapped.isLevelLink_link h)
    (X.toCapped.isLevelLink_link h) hd (hX.isSeparated_link hs)
    (hX.isLevelLink_join hJ h hL hK hd)
    (hX.isLevelLink_join hJ h ((hX.side false).toCapped.isLevelLink_link (hs false))
      ((hX.side true).toCapped.isLevelLink_link (hs true)) (hX.isSeparated_link hs)) e x y
  exact key.symm.trans
    (LinearMap.congr_fun (A.pathMap_const h.isRegular (X.toCapped.isLevelLink_link h) c) _)

end Levels

section Steps

variable {J : Finset Bool} {Js : Bool → Finset Unit} (hJ : ∀ b, Js b = sideSet J b)

/-- **Slabs act side by side.** -/
theorem slab_sideMul {p : P} {t t' : ℝ} (ht : t ≤ t') (h : X.toCapped.IsLevel J (p, t))
    (h' : X.toCapped.IsLevel J (p, t')) (hs : ∀ b, (hX.side b).toCapped.IsLevel (Js b) (p, t))
    (hs' : ∀ b, (hX.side b).toCapped.IsLevel (Js b) (p, t')) {a b c : ℤ} (e : a + b = c)
    (x : A.space ((hX.side false).toCapped.link (hs false)) a)
    (y : A.space ((hX.side true).toCapped.link (hs true)) b) :
    X.toCapped.slab A ht h h' c (hX.sideMul S hJ h hs e x y) =
      hX.sideMul S hJ h' hs' e ((hX.side false).toCapped.slab A ht (hs false) (hs' false) a x)
        ((hX.side true).toCapped.slab A ht (hs true) (hs' true) b y) := by
  have hT := X.toCapped.isTransversal_slabPath ht h h'
  exact pathMap_beside (P := S) (hX.isUnion_sides hJ) (γ := slabPath p t t') (fun u => hT.2.2.1 u)
    (fun _ _ hx => by simpa [sideCoord] using hX.mem_sides hx)
    (fun _ _ hx => by simpa [sideCoord] using hX.mem_sides hx) hT
    ((hX.side false).toCapped.isTransversal_slabPath ht (hs false) (hs' false))
    ((hX.side true).toCapped.isTransversal_slabPath ht (hs true) (hs' true))
    (slabPath_zero p t t') (slabPath_one p t t') h.isRegular h'.isRegular
    ((hX.side false).toCapped.isLevelLink_link (hs false))
    ((hX.side false).toCapped.isLevelLink_link (hs' false))
    ((hX.side true).toCapped.isLevelLink_link (hs true))
    ((hX.side true).toCapped.isLevelLink_link (hs' true)) (X.toCapped.isLevelLink_link h)
    (X.toCapped.isLevelLink_link h') (hX.isSeparated_link hs) (hX.isSeparated_link hs') _ _ e x y

omit [FiniteDimensional ℝ P] in
/-- A point of a small ball round a point is on its side. -/
theorem sideCoord_of_mem_closedBall {p : P} {b : Bool} {t : ℝ}
    (hr : 2 * (t - (X.centre b p).2) / X.tilt p < sideCoord b (X.centre b p).1) {x : R3}
    (hx : x ∈ closedBall (X.toCapped.centre b p) (X.toCapped.radius b (p, t))) :
    0 < sideCoord b x := by
  have h1 : |x 0 - (X.centre b p).1 0| ≤ dist x (X.centre b p).1 := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - (X.centre b p).1) 0
  have h2 : dist x (X.centre b p).1 ≤ 2 * (t - (X.centre b p).2) / X.tilt p := mem_closedBall.1 hx
  cases b <;> simp only [sideCoord, Bool.false_eq_true, if_false, if_true] at hr ⊢ <;>
    linarith [(abs_le.1 (h1.trans h2)).1, (abs_le.1 (h1.trans h2)).2]

/-- The class at a section of a class at the section of its side. -/
def sectLift {b : Bool} {q : P × ℝ} (hi : q ∈ (X.toCapped.sect b).dom) (n : ℤ) :
    A.space ((hX.side b).toCapped.sectLink (i := ()) hi) n →ₗ[k]
      A.space (X.toCapped.sectLink hi) n :=
  A.relabel (X.toCapped.sect_regular' b q hi)
    ((hX.agreeOn_sect b).isLevelLink hi ((hX.side b).toCapped.sect_regular' () q hi)
      ((hX.side b).toCapped.isLevelLink_sectLink hi))
    (X.toCapped.isLevelLink_sectLink hi) n

/-- **An insertion left of the plane acts on the left side**, with the Koszul sign. -/
theorem ins_left (hP : RefinesSplit Bp S) {p : P} {t : ℝ}
    (h : X.toCapped.IsLevel J (p, t)) (hs : ∀ b, (hX.side b).toCapped.IsLevel (Js b) (p, t))
    (hm : false ∈ J) (hm' : () ∈ Js false) (hi : (p, t) ∈ (X.toCapped.sect false).dom)
    (hr : 2 * (t - (X.centre false p).2) / X.tilt p < sideCoord false (X.centre false p).1)
    (hJ' : ∀ b, (bif b then Js true else (Js false).erase ()) = sideSet (J.erase false) b)
    (hs' : ∀ b, (hX.side b).toCapped.IsLevel (bif b then Js true else (Js false).erase ()) (p, t))
    {a b ab c ac m : ℤ} (hab : a + b = ab) (e₁ : ab + c = m) (hac : a + c = ac) (e₂ : ac + b = m)
    (x : A.space ((hX.side false).toCapped.link (hs false)) a)
    (y : A.space ((hX.side true).toCapped.link (hs true)) b)
    (w : A.space ((hX.side false).toCapped.sectLink (i := ()) hi) c) :
    LasagnaMachine.CappedSystem.ins X.toCapped Bp hm h hi e₁ (hX.sectLift hi c w)
        (hX.sideMul S hJ h hs hab x y) =
      ((-1 : k) ^ (b * c)) • hX.sideMul S hJ' (h.erase hm hi) hs' e₂
        (LasagnaMachine.CappedSystem.ins (hX.side false).toCapped Bp hm' (hs false) hi hac w x)
        y := by
  set Y := (hX.side false).toCapped
  set Y' := (hX.side true).toCapped
  have hL := Y.isLevelLink_link (hs false)
  have hK := Y'.isLevelLink_link (hs true)
  have hsep := hX.isSeparated_link hs
  have hj := hX.isLevelLink_join hJ h hL hK hsep
  have hS := (hX.agreeOn_sect false).isLevelLink hi (Y.sect_regular' () _ hi)
    (Y.isLevelLink_sectLink hi)
  have hb := Y.isBallSplit hm' (hs false) hi
  have hball : ∀ z ∈ closedBall (X.toCapped.centre false p) (X.toCapped.radius false (p, t)),
      z 0 < 0 := fun z hz => by
    simpa [sideCoord] using sideCoord_of_mem_closedBall hr hz
  have hneg : ∀ z ∈ (Y.link (hs false)).2.carrier, z 0 < 0 := fun z hz => by
    simpa [sideCoord] using hX.link_side (hs false) hz
  have hpos : ∀ z ∈ (Y'.link (hs true)).2.carrier, 0 < z 0 := fun z hz => by
    simpa [sideCoord] using hX.link_side (hs true) hz
  have hbX : IsBallSplit ((Y.link (hs false)).join (Y'.link (hs true)) hsep)
      (Y.sectLink (i := ()) hi) (X.toCapped.centre false p) (X.toCapped.radius false (p, t)) := by
    refine ⟨hb.1, Set.disjoint_left.2 fun z hz hz' => ?_, hb.2.2⟩
    rcases (SpaceLink.mem_carrier_join _ _ hsep z).1 hz with hz | hz
    · exact Set.disjoint_left.1 hb.2.1 hz hz'
    · exact not_le.2 (hball z hz') (hpos z hz).le
  have h' : IsSeparated ((Y.link (hs false)).insert (Y.sectLink (i := ()) hi) hb)
      (Y'.link (hs true)) :=
    ⟨0, fun z hz => ((mem_insert_iff _ _ hb z).1 hz).elim (hneg z) fun hz' =>
      hball z (ball_subset_closedBall (hb.1 hz')), hpos⟩
  have hiX := (X.toCapped.isUnion' J false hm).isLevelLink_append ⟨h.mem, hi⟩ h.isRegular
    (X.toCapped.sect_regular' false _ hi) hj hS hbX.disjoint
  have hins := Y.isLevelLink_insert hm' (hs false) hi
  have h₁ := LasagnaMachine.CappedSystem.ins_relabel X.toCapped Bp hm h hi hj hS
    (X.toCapped.isLevelLink_link (h.erase hm hi)) hbX hiX e₁ (S.mul hsep hab x y) w
  rw [show A.relabel _ (X.toCapped.isLevelLink_link (h.erase hm hi))
      (X.toCapped.isLevelLink_link (h.erase hm hi)) m = LinearMap.id from A.pathMap_const _ _ m,
    levelMul_beside_left hP (h.erase hm hi).isRegular hneg hpos hball hsep hbX hb h' hiX
      (hX.isLevelLink_join hJ' (h.erase hm hi) hins hK h') _ hab hac e₁ e₂ x y w] at h₁
  have key := hX.sideMul_relabel S hJ' (h.erase hm hi) hs' hins hK h' e₂ (Bp.mul hb hac x w) y
  rw [show A.relabel (hs' true).isRegular hK (Y'.isLevelLink_link (hs' true)) b y = y from
    LinearMap.congr_fun (A.pathMap_const (hs true).isRegular hK b) y] at key
  exact h₁.trans (congrArg (fun z => ((-1 : k) ^ (b * c)) • z) key.symm)

/-- **An insertion right of the plane acts on the right side.** -/
theorem ins_right (hP : RefinesSplit Bp S) {p : P} {t : ℝ}
    (h : X.toCapped.IsLevel J (p, t)) (hs : ∀ b, (hX.side b).toCapped.IsLevel (Js b) (p, t))
    (hm : true ∈ J) (hm' : () ∈ Js true) (hi : (p, t) ∈ (X.toCapped.sect true).dom)
    (hr : 2 * (t - (X.centre true p).2) / X.tilt p < sideCoord true (X.centre true p).1)
    (hJ' : ∀ b, (bif b then (Js true).erase () else Js false) = sideSet (J.erase true) b)
    (hs' : ∀ b, (hX.side b).toCapped.IsLevel (bif b then (Js true).erase () else Js false) (p, t))
    {a b ab c bc m : ℤ} (hab : a + b = ab) (e₁ : ab + c = m) (hbc : b + c = bc) (e₂ : a + bc = m)
    (x : A.space ((hX.side false).toCapped.link (hs false)) a)
    (y : A.space ((hX.side true).toCapped.link (hs true)) b)
    (w : A.space ((hX.side true).toCapped.sectLink (i := ()) hi) c) :
    LasagnaMachine.CappedSystem.ins X.toCapped Bp hm h hi e₁ (hX.sectLift hi c w)
        (hX.sideMul S hJ h hs hab x y) =
      hX.sideMul S hJ' (h.erase hm hi) hs' e₂ x
        (LasagnaMachine.CappedSystem.ins (hX.side true).toCapped Bp hm' (hs true) hi hbc w y) := by
  set Y := (hX.side false).toCapped
  set Y' := (hX.side true).toCapped
  have hL := Y.isLevelLink_link (hs false)
  have hK := Y'.isLevelLink_link (hs true)
  have hsep := hX.isSeparated_link hs
  have hj := hX.isLevelLink_join hJ h hL hK hsep
  have hS := (hX.agreeOn_sect true).isLevelLink hi (Y'.sect_regular' () _ hi)
    (Y'.isLevelLink_sectLink hi)
  have hb := Y'.isBallSplit hm' (hs true) hi
  have hball : ∀ z ∈ closedBall (X.toCapped.centre true p) (X.toCapped.radius true (p, t)),
      0 < z 0 := fun z hz => by
    simpa [sideCoord] using sideCoord_of_mem_closedBall hr hz
  have hneg : ∀ z ∈ (Y.link (hs false)).2.carrier, z 0 < 0 := fun z hz => by
    simpa [sideCoord] using hX.link_side (hs false) hz
  have hpos : ∀ z ∈ (Y'.link (hs true)).2.carrier, 0 < z 0 := fun z hz => by
    simpa [sideCoord] using hX.link_side (hs true) hz
  have hbX : IsBallSplit ((Y.link (hs false)).join (Y'.link (hs true)) hsep)
      (Y'.sectLink (i := ()) hi) (X.toCapped.centre true p) (X.toCapped.radius true (p, t)) := by
    refine ⟨hb.1, Set.disjoint_left.2 fun z hz hz' => ?_, hb.2.2⟩
    rcases (SpaceLink.mem_carrier_join _ _ hsep z).1 hz with hz | hz
    · exact not_le.2 (hball z hz') (hneg z hz).le
    · exact Set.disjoint_left.1 hb.2.1 hz hz'
  have h' : IsSeparated (Y.link (hs false))
      ((Y'.link (hs true)).insert (Y'.sectLink (i := ()) hi) hb) :=
    ⟨0, hneg, fun z hz => ((mem_insert_iff _ _ hb z).1 hz).elim (hpos z) fun hz' =>
      hball z (ball_subset_closedBall (hb.1 hz'))⟩
  have hiX := (X.toCapped.isUnion' J true hm).isLevelLink_append ⟨h.mem, hi⟩ h.isRegular
    (X.toCapped.sect_regular' true _ hi) hj hS hbX.disjoint
  have hins := Y'.isLevelLink_insert hm' (hs true) hi
  have h₁ := LasagnaMachine.CappedSystem.ins_relabel X.toCapped Bp hm h hi hj hS
    (X.toCapped.isLevelLink_link (h.erase hm hi)) hbX hiX e₁ (S.mul hsep hab x y) w
  rw [show A.relabel _ (X.toCapped.isLevelLink_link (h.erase hm hi))
      (X.toCapped.isLevelLink_link (h.erase hm hi)) m = LinearMap.id from A.pathMap_const _ _ m,
    levelMul_beside_right hP (h.erase hm hi).isRegular hneg hpos hball hsep hbX hb h' hiX
      (hX.isLevelLink_join hJ' (h.erase hm hi) hL hins h') _ hab hbc e₁ e₂ x y w] at h₁
  have key := hX.sideMul_relabel S hJ' (h.erase hm hi) hs' hL hins h' e₂ x (Bp.mul hb hbc y w)
  rw [show A.relabel (hs' false).isRegular hL (Y.isLevelLink_link (hs' false)) a x = x from
    LinearMap.congr_fun (A.pathMap_const (hs false).isRegular hL a) x] at key
  exact h₁.trans key.symm

/-- The classes of empty levels multiply to the class of the empty level. -/
theorem sideMul_one (hone : ∀ (L : SpaceLink) (hL : L.1 = 0), Bp.one L hL = S.one L hL) {q : P × ℝ}
    (h : X.toCapped.IsLevel J q) (hs : ∀ b, (hX.side b).toCapped.IsLevel (Js b) q)
    (he : ∀ x, (q, x) ∉ (X.familyOf J).carrier)
    (h₀ : ((hX.side false).toCapped.link (hs false)).1 = 0)
    (h₁ : ((hX.side true).toCapped.link (hs true)).1 = 0) (h₂ : (X.toCapped.link h).1 = 0) :
    hX.sideMul S hJ h hs (add_zero (0 : ℤ)) (Bp.one _ h₀) (Bp.one _ h₁) = Bp.one _ h₂ := by
  have hj : (((hX.side false).toCapped.link (hs false)).join
      ((hX.side true).toCapped.link (hs true)) (hX.isSeparated_link hs)).1 = 0 := by
    show _ + _ = 0
    omega
  show A.relabel _ _ _ 0 (S.mul _ _ (Bp.one _ h₀) (Bp.one _ h₁)) = _
  rw [mul_one_one hone h₀ h₁ _ hj]
  exact LasagnaMachine.BallProduct.pathMap_one Bp _ (fun _ x => he x) hj h₂ _ _

end Steps

variable {p : P} {τ : ℝ}

/-- The value of a system with one point at a run. -/
theorem value_unit (Y : CappedSystem P Unit) {a t : ℝ} (ha : (p, a) ∈ (Y.sect ()).dom)
    (ht : Y.IsLevel ∅ (p, τ)) (hta : t ≤ a) (hat : a ≤ τ) (h₀ : Y.IsLevel Finset.univ (p, t))
    (he : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (Y.family Finset.univ).carrier)
    (h₁ : Y.IsLevel Finset.univ (p, a)) (h₂ : Y.IsLevel ∅ (p, a)) {r : Unit → ℕ} {c : ℤ}
    (e : ∑ _u : Unit, c = c) (w : A.space (Y.sectLink ha) c) :
    LasagnaMachine.CappedSystem.value Y Bp (fun _ => ha) ht r e (fun _ => w) =
      Y.slab A hat h₂ ht c
        (LasagnaMachine.CappedSystem.ins Y Bp (Finset.mem_univ _) h₁ ha (zero_add c) w
          (Y.slab A hta h₀ h₁ 0 (Bp.one _ (Y.link_fst_eq_zero h₀ (he t le_rfl))))) := by
  have hrun : Y.IsRun p τ (fun _ => a) t [()] :=
    ⟨⟨Finset.mem_univ _, hta, h₀, h₁, ha, rfl, hat, h₂, ht⟩, he⟩
  refine (DFunLike.congr_fun (LasagnaMachine.CappedSystem.value_eq Y Bp (fun _ => ha) ht
    (Function.injective_of_subsingleton r) e (fun _ => ha) hrun) _).trans ?_
  have hk : koszulExp (fun _ : Unit => c) r [()] = 0 := by simp [koszulExp]
  simp only [LasagnaMachine.CappedSystem.runValue, MultilinearMap.coe_mk, hk, zpow_zero, one_smul,
    Y.sectMove_self, LinearMap.id_apply]
  have key : ∀ {z : ℤ} (ez : 0 + c = z)
      (es : 0 + (([()] : List Unit).map fun _ => c).sum = z),
      LasagnaMachine.CappedSystem.fold Y Bp (fun _ => ha) (fun _ => w) Finset.univ t [()] τ hrun.1
          es (Bp.one _ hrun.link_fst_eq_zero) =
        Y.slab A hat h₂ ht z (LasagnaMachine.CappedSystem.ins Y Bp (Finset.mem_univ _) h₁ ha ez w
          (Y.slab A hta h₀ h₁ 0 (Bp.one _ hrun.link_fst_eq_zero))) := by
    rintro _ rfl es
    simp only [LasagnaMachine.CappedSystem.fold, LinearMap.comp_apply, SpaceTheory.castDeg_rfl]
    rfl
  exact key _ _

/-- The value of a system with two points at a run in which `false` comes first. -/
theorem value_bool (Z : CappedSystem P Bool) {a t : ℝ} (ha : ∀ b, (p, a) ∈ (Z.sect b).dom)
    (ht : Z.IsLevel ∅ (p, τ)) (hta : t ≤ a) (hat : a ≤ τ) (h₀ : Z.IsLevel Finset.univ (p, t))
    (he : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (Z.family Finset.univ).carrier)
    (h₁ : Z.IsLevel Finset.univ (p, a)) (h₂ : Z.IsLevel (Finset.univ.erase false) (p, a))
    (h₃ : Z.IsLevel ∅ (p, a)) {r : Bool → ℕ} (hr : r false < r true) {d : Bool → ℤ} {c m : ℤ}
    (e : ∑ b, d b = m) (e₁ : 0 + d false = c) (e₂ : c + d true = m)
    (w : ∀ b, A.space (Z.sectLink (ha b)) (d b)) :
    LasagnaMachine.CappedSystem.value Z Bp ha ht r e w =
      Z.slab A hat h₃ ht m
        (LasagnaMachine.CappedSystem.ins Z Bp (show true ∈ (Finset.univ : Finset Bool).erase false
            by decide) h₂ (ha true) e₂ (w true)
          (LasagnaMachine.CappedSystem.ins Z Bp (Finset.mem_univ _) h₁ (ha false) e₁ (w false)
            (Z.slab A hta h₀ h₁ 0 (Bp.one _ (Z.link_fst_eq_zero h₀ (he t le_rfl)))))) := by
  have hrun : Z.IsRun p τ (fun _ => a) t [false, true] :=
    ⟨⟨Finset.mem_univ _, hta, h₀, h₁, ha false, by simp, le_rfl, h₂, h₂, ha true, by decide, hat,
      h₃, ht⟩, he⟩
  have hinj : Function.Injective r := fun b b' hb => by
    cases b <;> cases b'
    all_goals first | rfl | exact absurd hb hr.ne | exact absurd hb hr.ne'
  refine (DFunLike.congr_fun (LasagnaMachine.CappedSystem.value_eq Z Bp ha ht hinj e ha hrun)
    _).trans ?_
  have hk : koszulExp d r [false, true] = 0 := by simp [koszulExp, hr.not_gt]
  simp only [LasagnaMachine.CappedSystem.runValue, MultilinearMap.coe_mk, hk, zpow_zero, one_smul,
    Z.sectMove_self, LinearMap.id_apply]
  subst e₁ e₂
  simp only [LasagnaMachine.CappedSystem.fold, LinearMap.comp_apply, SpaceTheory.castDeg_rfl,
    CappedSystem.slab_refl, LinearMap.id_apply]
  rfl

/-- **The value of a parted surface is the product of the values of its sides.** -/
theorem exists_value_eq (hP : RefinesSplit Bp S)
    (hone : ∀ (L : SpaceLink) (hL : L.1 = 0), Bp.one L hL = S.one L hL)
    (hh : (X.centre false p).2 = (X.centre true p).2) (hτ : X.toCapped.IsLevel ∅ (p, τ))
    (hτs : ∀ b, (hX.side b).toCapped.IsLevel ∅ (p, τ)) :
    ∃ (t : ℝ) (ha : ∀ b, (p, t) ∈ (X.toCapped.sect b).dom),
      ∀ {r : Bool → ℕ} (_ : r false < r true) {rs : Unit → ℕ} {d : Bool → ℤ} {m : ℤ}
        (e : ∑ b, d b = m) (e' : d false + d true = m)
        (w : ∀ b, A.space ((hX.side b).toCapped.sectLink (i := ()) (ha b)) (d b)),
        LasagnaMachine.CappedSystem.value X.toCapped Bp ha hτ r e
            (fun b => hX.sectLift (ha b) (d b) (w b)) =
          hX.sideMul S (Js := fun _ => ∅) (fun b => by simp [sideSet]) hτ hτs e'
            (LasagnaMachine.CappedSystem.value (hX.side false).toCapped Bp (fun _ => ha false)
              (hτs false) rs (Fintype.sum_unique fun _ : Unit => d false) fun _ => w false)
            (LasagnaMachine.CappedSystem.value (hX.side true).toCapped Bp (fun _ => ha true)
              (hτs true) rs (Fintype.sum_unique fun _ : Unit => d true) fun _ => w true) := by
  classical
  set Z := X.toCapped
  set h₀ := (X.centre false p).2 with h₀def
  have hhb : ∀ b, (X.centre b p).2 = h₀ := fun b => by cases b; exacts [rfl, hh.symm]
  have hτd : ∀ b, h₀ < τ := fun b => hhb b ▸ ((Z.dom_family' ∅ _).1 hτ.mem).2 b (by simp)
  have htilt := X.tilt_pos' p
  set δ := min (min (X.capOf p) (τ - h₀))
    (X.tilt p * min (sideCoord false (X.centre false p).1) (sideCoord true (X.centre true p).1) / 2)
  have hδ : 0 < δ := lt_min (lt_min (X.capOf_pos p) (sub_pos.2 (hτd false)))
    (by have := lt_min (hX.centre p false) (hX.centre p true); positivity)
  obtain ⟨t, ⟨ht₀, ht₁⟩, hgood⟩ := Z.exists_isGood p (show h₀ < h₀ + δ by linarith)
  have htcap : t < h₀ + X.capOf p := ht₁.trans_le (by
    linarith [(min_le_left _ _).trans (min_le_left (X.capOf p) (τ - h₀)) |>
      fun h : δ ≤ X.capOf p => h])
  have htτ : t ≤ τ := ht₁.le.trans (by
    linarith [(min_le_left _ _).trans (min_le_right (X.capOf p) (τ - h₀)) |>
      fun h : δ ≤ τ - h₀ => h])
  have hr : ∀ b, 2 * (t - (X.centre b p).2) / X.tilt p < sideCoord b (X.centre b p).1 := fun b => by
    have h1 : δ ≤ X.tilt p *
        min (sideCoord false (X.centre false p).1) (sideCoord true (X.centre true p).1) / 2 :=
      min_le_right _ _
    have h2 : min (sideCoord false (X.centre false p).1) (sideCoord true (X.centre true p).1) ≤
        sideCoord b (X.centre b p).1 := by
      cases b
      exacts [min_le_left _ _, min_le_right _ _]
    rw [div_lt_iff₀ htilt, hhb b]
    nlinarith
  have ha : ∀ b, (p, t) ∈ (Z.sect b).dom := fun b => by
    refine ⟨?_, ?_⟩ <;> simp only [hhb b]
    exacts [ht₀, htcap]
  have hmid : ∀ J, Z.IsLevel J (p, t) := fun J => Z.isLevel_of_isGood hgood
    ((Z.dom_family' J _).2 ⟨fun b _ => (ha b).2, fun b _ => (ha b).1⟩)
  obtain ⟨U, hU, t₀, hempty⟩ := Z.exists_empty' p
  set t' := min t₀ t
  have hlow : ∀ u ≤ t', (p, u) ∈ (Z.family Finset.univ).dom := fun u hu =>
    (Z.dom_family' _ _).2 ⟨fun b _ => (hu.trans (min_le_right _ _)).trans_lt (ha b).2,
      fun b hb => absurd (Finset.mem_univ b) hb⟩
  have hnone : ∀ u ≤ t', ∀ x, ((p, u), x) ∉ (Z.family Finset.univ).carrier := fun u hu x =>
    hempty p (mem_of_mem_nhds hU) u (hu.trans (min_le_left _ _)) _ x (hlow u hu)
  have hbot : Z.IsLevel Finset.univ (p, t') :=
    ⟨hlow _ le_rfl, hlow _ le_rfl, fun U g _ x hx => absurd hx.2 (hnone _ le_rfl x)⟩
  refine ⟨t, ha, fun {r} hr' {rs} {d} {m} e e' w => ?_⟩
  -- the sides
  let J₁ : Bool → Finset Unit := fun _ => Finset.univ
  have hJ₁ : ∀ b, J₁ b = sideSet Finset.univ b := fun b => by simp [J₁, sideSet]
  let J₂ : Bool → Finset Unit :=
    fun b => bif b then J₁ true else (J₁ false).erase ()
  have hJ₂ : ∀ b, J₂ b = sideSet ((Finset.univ : Finset Bool).erase false) b := fun b => by
    cases b <;> decide
  let J₃ : Bool → Finset Unit := fun _ => ∅
  have hJ₃ : ∀ b, J₃ b = sideSet (((Finset.univ : Finset Bool).erase false).erase true) b :=
    fun b => by cases b <;> decide
  have hs₀ := hX.isLevel_side hJ₁ hbot
  have hs₁ := hX.isLevel_side hJ₁ (hmid _)
  have hs₂ := hX.isLevel_side hJ₂ (hmid _)
  have hs₃ := hX.isLevel_side hJ₃ (hmid _)
  have hne : ∀ (b : Bool) (u : ℝ), u ≤ t' → ∀ x,
      ((p, u), x) ∉ ((hX.side b).familyOf Finset.univ).carrier := fun b u hu x hx =>
    hnone u hu x ((hX.mem_family_side Finset.univ b ((p, u), x)).1 (by
      rw [← hJ₁ b]; exact hx)).1
  have hf := value_unit (Bp := Bp) (hX.side false).toCapped (ha false) (hτs false) (min_le_right _ _)
    htτ (hs₀ false) (hne false) (hs₁ false) (hs₃ false) (r := rs)
    (Fintype.sum_unique fun _ : Unit => d false) (w false)
  have ht := value_unit (Bp := Bp) (hX.side true).toCapped (ha true) (hτs true) (min_le_right _ _)
    htτ (hs₀ true) (hne true) (hs₁ true) (hs₃ true) (r := rs)
    (Fintype.sum_unique fun _ : Unit => d true) (w true)
  refine (value_bool (Bp := Bp) Z ha hτ (min_le_right _ _) htτ hbot hnone (hmid _) (hmid _) (hmid _)
    hr' e (c := d false) (zero_add _) e' _).trans ?_
  have h0 : ∀ b, ((hX.side b).toCapped.link (hs₀ b)).1 = 0 := fun b =>
    (hX.side b).toCapped.link_fst_eq_zero (hs₀ b) (hne b t' le_rfl)
  rw [hf, ht]
  have s₁ := hX.slab_sideMul S hJ₁ (min_le_right t₀ t) hbot (hmid _) hs₀ hs₁ (add_zero (0 : ℤ))
    (Bp.one _ (h0 false)) (Bp.one _ (h0 true))
  rw [hX.sideMul_one S hJ₁ hone hbot hs₀ (hnone _ le_rfl) (h0 false) (h0 true)
    (Z.link_fst_eq_zero hbot (hnone _ le_rfl))] at s₁
  erw [s₁]
  erw [hX.ins_left S hJ₁ hP (hmid _) hs₁ (Finset.mem_univ _) (Finset.mem_univ _) (ha false)
    (hr false) hJ₂ hs₂ (add_zero 0) (zero_add (d false)) (zero_add (d false)) (add_zero (d false))]
  simp only [zero_mul, zpow_zero, one_smul]
  erw [hX.ins_right S hJ₂ hP (hmid _) hs₂ (by decide) (Finset.mem_univ _) (ha true) (hr true)
    (fun b => by cases b <;> decide) (fun b => by cases b; exacts [hs₃ false, hs₃ true])
    (add_zero (d false)) e' (zero_add (d true)) e']
  exact hX.slab_sideMul S (Js := fun _ => ∅) (fun b => by simp [sideSet]) htτ (hmid _) hτ hs₃ hτs
    e' _ _

end FurtherProofs.LasagnaAlgebra.IsParted

end
