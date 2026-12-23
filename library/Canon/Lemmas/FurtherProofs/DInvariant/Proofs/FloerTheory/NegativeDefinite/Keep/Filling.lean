import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Lattice.MeridianOrder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.RelativeRestriction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SingularHomology.ProductCircleFirst
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Orders of the fillings of one exterior

An open tube `Circle × ℂ` with closed core in a space shows the first homology of the space as
that of the complement of the core modulo the class of a meridian.  If the second homology of
the space is torsion, no non-zero multiple of the meridian vanishes in the complement.  So if
two fillings of one exterior have the same finite order, the filling along the sum of their
meridians, when finite, has twice this order.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TubeFilling.firstHomologyOrder_eq_index`:
  the order of a filling.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TubeFilling.infinite`: the complement has
  infinite first homology.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.map_diagonal_generator`: the class of the
  diagonal of a torus.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.index_zmultiples_add`: the order along the
  sum.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_zsmul_eq_zero_homology_two`:
  rational homology spheres. -/

open CategoryTheory Set Function Topology AddSubgroup FurtherProofs.DInvariant.AddSubgroup

open scoped Manifold

open SingularHomology FurtherProofs.DInvariant.SingularHomology

open SingularHomology.integralH1 (map map_comp map_comp_apply map_eq_of_homotopic
  surjective_map_of_comp_homotopic_id range_map_sup_range_map_eq_top)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The class of the counterclockwise loop of the circle. -/
def windingOne : integralH1 Circle :=
  (Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv).symm 1

/-- The class of the counterclockwise loop generates. -/
theorem exists_zsmul_windingOne (u : integralH1 Circle) : ∃ k : ℤ, k • windingOne = u := by
  let e := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  refine ⟨e u, e.injective ?_⟩
  rw [map_zsmul]
  show e u • e (e.symm 1) = e u
  rw [e.apply_symm_apply, smul_eq_mul, mul_one]

/-- No non-zero multiple of the class of the counterclockwise loop is zero. -/
theorem eq_zero_of_zsmul_windingOne {k : ℤ} (h : k • windingOne = 0) : k = 0 := by
  let e := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  have h' := congrArg e h
  rw [map_zsmul, map_zero] at h'
  simpa [e, windingOne] using h'

/-- **The diagonal of a torus** has the sum of the classes of the two factors. -/
theorem map_diagonal_generator {Z : Type} [TopologicalSpace Z] (F : C(Circle × Circle, Z)) :
    map (F.comp ⟨fun z => (z, z), by fun_prop⟩) windingOne =
      map (F.comp ⟨fun z => (z, 1), by fun_prop⟩) windingOne +
        map (F.comp ⟨fun z => (1, z), by fun_prop⟩) windingOne := by
  set d : C(Circle, Circle × Circle) := ⟨fun z => (z, z), by fun_prop⟩
  have h : map (FundamentalGroup.sliceLeft (1 : Circle) : C(Circle, Circle × Circle))
        (map (ContinuousMap.fst : C(Circle × Circle, Circle)) (map d windingOne)) +
      map (FundamentalGroup.sliceRight (1 : Circle) : C(Circle, Circle × Circle))
        (map (ContinuousMap.snd : C(Circle × Circle, Circle)) (map d windingOne)) =
      map d windingOne := eq_slice_add_slice 1 1 _
  have h₁ : map (ContinuousMap.fst : C(Circle × Circle, Circle)) (map d windingOne) = windingOne := by
    rw [← map_comp_apply, show (ContinuousMap.fst : C(Circle × Circle, Circle)).comp d =
      ContinuousMap.id Circle from rfl, integralH1.map_id, LinearMap.id_apply]
  have h₂ : map (ContinuousMap.snd : C(Circle × Circle, Circle)) (map d windingOne) = windingOne := by
    rw [← map_comp_apply, show (ContinuousMap.snd : C(Circle × Circle, Circle)).comp d =
      ContinuousMap.id Circle from rfl, integralH1.map_id, LinearMap.id_apply]
  rw [h₁, h₂] at h
  rw [map_comp_apply F d, ← h, map_add, ← map_comp_apply, ← map_comp_apply]
  rfl

/-- **The order along the sum.**  If two slopes of an infinite group give the same finite order
and their sum a finite one, the sum gives twice the order. -/
theorem index_zmultiples_add {G : Type*} [AddCommGroup G] [Infinite G] {a b : G}
    (ha : (zmultiples a).index ≠ 0) (hb : (zmultiples b).index = (zmultiples a).index)
    (hab : (zmultiples (a + b)).index ≠ 0) :
    (zmultiples (a + b)).index = 2 * (zmultiples a).index := by
  obtain ⟨π, hπ, hfin, ha'⟩ := exists_addMonoidHom_int ha
  have hker : ∀ g : G, π g = 0 → (zmultiples g).index = 0 := fun g h0 => by
    have hle : zmultiples g ≤ π.ker := zmultiples_le.2 (AddMonoidHom.mem_ker.2 h0)
    have h1 : π.ker.index = 0 := by
      rw [index_ker, AddMonoidHom.range_eq_top.2 hπ, Nat.card_eq_zero]
      exact Or.inr (Infinite.of_injective (fun k : ℤ => (⟨k, mem_top k⟩ : (⊤ : AddSubgroup ℤ)))
        fun _ _ h => congrArg Subtype.val h)
    exact Nat.eq_zero_of_zero_dvd (h1 ▸ index_dvd_of_le hle)
  have hb' : π b ≠ 0 := fun h0 => ha (hb ▸ hker b h0)
  have hab' : π (a + b) ≠ 0 := fun h0 => hab (hker _ h0)
  rw [index_zmultiples_of_finite_ker hπ hb', index_zmultiples_of_finite_ker hπ ha'] at hb
  have e : (π b).natAbs = (π a).natAbs := Nat.eq_of_mul_eq_mul_left Nat.card_pos hb
  rw [index_zmultiples_of_finite_ker hπ hab', index_zmultiples_of_finite_ker hπ ha', map_add]
  rcases Int.natAbs_eq_natAbs_iff.1 e with e' | e'
  · rw [e', show π a + π a = 2 * π a by ring, Int.natAbs_mul]
    simp only [show (2 : ℤ).natAbs = 2 from rfl]
    ring
  · exact absurd (by rw [map_add, e', add_neg_cancel]) hab'

/-- An open tube with the complement of its core embedded openly, and a loop of the complement
which is a meridian. -/
structure TubeFilling (A Z : Type) [TopologicalSpace A] [TopologicalSpace Z] where
  /-- The tube. -/
  tube : C(Circle × ℂ, A)
  /-- The inclusion of the complement of the core. -/
  incl : C(Z, A)
  isOpenEmbedding_tube : IsOpenEmbedding tube
  isOpenEmbedding_incl : IsOpenEmbedding incl
  range_incl : range incl = (range fun z : Circle => tube (z, 0))ᶜ
  /-- The meridian. -/
  meridian : C(Circle, Z)
  incl_meridian : ∀ θ : Circle, incl (meridian θ) = tube (1, (θ : ℂ))

namespace TubeFilling

variable {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] (F : TubeFilling A Z)

/-- The class of the meridian. -/
def meridianClass : integralH1 Z := map F.meridian windingOne

/-- The intersection of the tube and the complement of the core. -/
@[reducible] def Cuff : Type := Circle × ↥(({0} : Set ℂ)ᶜ)

/-- The tube without its core in the tube. -/
def cuffToTube : C(Cuff, Circle × ℂ) := ⟨fun p => (p.1, p.2.1), by fun_prop⟩

/-- The unit circle in the punctured plane. -/
def circleToPunctured : C(Circle, ↥(({0} : Set ℂ)ᶜ)) :=
  ⟨fun θ => ⟨(θ : ℂ), by simp [Circle.coe_ne_zero]⟩, by fun_prop⟩

/-- The direction of a non-zero number. -/
def puncturedToCircle : C(↥(({0} : Set ℂ)ᶜ), Circle) :=
  ⟨fun w => ⟨(‖(w : ℂ)‖ : ℂ)⁻¹ * (w : ℂ), mem_sphere_zero_iff_norm.2 (by
      have : (w : ℂ) ≠ 0 := w.2
      simp [norm_ne_zero_iff.2 this])⟩, by
    refine Continuous.subtype_mk (Continuous.mul (Continuous.inv₀ ?_ fun w => ?_) ?_) _
    · fun_prop
    · have : (w : ℂ) ≠ 0 := w.2
      simp [this]
    · fun_prop⟩

/-- The direction of a unit number is itself. -/
theorem puncturedToCircle_comp : puncturedToCircle.comp circleToPunctured = ContinuousMap.id Circle :=
  ContinuousMap.ext fun θ => Subtype.ext (show ((‖(θ : ℂ)‖ : ℂ)⁻¹ * (θ : ℂ)) = θ by simp [Circle.norm_coe])

/-- The punctured plane deforms into the circle. -/
theorem homotopic_circleToPunctured :
    (circleToPunctured.comp puncturedToCircle).Homotopic (ContinuousMap.id _) := by
  have hpos : ∀ (s : unitInterval) (w : ↥(({0} : Set ℂ)ᶜ)),
      0 < (1 - (s : ℝ)) * ‖(w : ℂ)‖⁻¹ + (s : ℝ) := fun s w => by
    have hw : 0 < ‖(w : ℂ)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 w.2)
    rcases s.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using hw
    · nlinarith [s.2.2]
  refine ⟨⟨⟨fun p => ⟨(((1 - (p.1 : ℝ)) * ‖(p.2 : ℂ)‖⁻¹ + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos _ _).ne') p.2.2⟩, ?_⟩, fun w => ?_, fun w => ?_⟩⟩
  · refine Continuous.subtype_mk (Continuous.mul (Complex.continuous_ofReal.comp
      (Continuous.add (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun p => ?_))
        (by fun_prop))) (by fun_prop)) _
    exact norm_ne_zero_iff.2 p.2.2
  · exact Subtype.ext (show (((1 - ((0 : unitInterval) : ℝ)) * ‖(w : ℂ)‖⁻¹ + ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (w : ℂ) =
      (‖(w : ℂ)‖ : ℂ)⁻¹ * (w : ℂ) by simp)
  · exact Subtype.ext (show (((1 - ((1 : unitInterval) : ℝ)) * ‖(w : ℂ)‖⁻¹ + ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * (w : ℂ) =
      (w : ℂ) by simp)

/-- The tube without its core in the complement. -/
def cuffToComplement : C(Cuff, Z) :=
  have hmem : ∀ p : Cuff, F.tube (p.1, p.2.1) ∈ range F.incl := fun p => by
    rw [F.range_incl]
    rintro ⟨z, hz⟩
    exact p.2.2 (congrArg Prod.snd (F.isOpenEmbedding_tube.injective hz)).symm
  (F.isOpenEmbedding_incl.toIsEmbedding.toHomeomorph.symm : C(range F.incl, Z)).comp
    ⟨fun p => ⟨F.tube (p.1, p.2.1), hmem p⟩, (F.tube.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- The square of the tube and the complement commutes. -/
theorem incl_cuffToComplement (p : Cuff) : F.incl (F.cuffToComplement p) = F.tube (p.1, p.2.1) :=
  congrArg Subtype.val (F.isOpenEmbedding_incl.toIsEmbedding.toHomeomorph.apply_symm_apply _)

/-- The meridian is a loop of the cuff. -/
theorem cuffToComplement_meridian :
    F.cuffToComplement.comp ((FundamentalGroup.sliceRight (1 : Circle)).comp circleToPunctured) =
      F.meridian :=
  ContinuousMap.ext fun θ => F.isOpenEmbedding_incl.injective <| by
    rw [ContinuousMap.comp_apply, incl_cuffToComplement, F.incl_meridian]
    rfl

/-- The tube and the complement form a Mayer–Vietoris square. -/
theorem isMayerVietorisSquare :
    IsMayerVietorisSquare (TopCat.ofHom F.cuffToComplement) (TopCat.ofHom cuffToTube)
      (TopCat.ofHom F.incl) (TopCat.ofHom F.tube) where
  w := by
    ext p
    exact F.incl_cuffToComplement p
  isEmbedding_fst := by
    refine IsEmbedding.of_comp F.cuffToComplement.continuous F.incl.continuous ?_
    show IsEmbedding ((F.incl : Z → A) ∘ F.cuffToComplement)
    rw [show (F.incl : Z → A) ∘ F.cuffToComplement = F.tube ∘ cuffToTube from
      funext F.incl_cuffToComplement]
    exact F.isOpenEmbedding_tube.toIsEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  isEmbedding_left := F.isOpenEmbedding_incl.toIsEmbedding
  isEmbedding_right := F.isOpenEmbedding_tube.toIsEmbedding
  exists_of_eq z q h := by
    have hne : q.2 ≠ 0 := fun h0 => by
      have : F.incl z ∈ (range fun z : Circle => F.tube (z, 0))ᶜ := F.range_incl ▸ mem_range_self z
      refine this ⟨q.1, (congrArg F.tube (show (q.1, (0 : ℂ)) = q from Prod.ext rfl h0.symm)).trans ?_⟩
      exact h.symm
    exact ⟨(q.1, ⟨q.2, hne⟩),
      F.isOpenEmbedding_incl.injective ((F.incl_cuffToComplement _).trans h.symm), rfl⟩
  cover := by
    show interior (range F.incl) ∪ interior (range F.tube) = univ
    rw [F.isOpenEmbedding_incl.isOpen_range.interior_eq,
      F.isOpenEmbedding_tube.isOpen_range.interior_eq, F.range_incl]
    refine eq_univ_of_forall fun x => (em _).symm.imp_right ?_
    rintro ⟨z, rfl⟩
    exact mem_range_self _

/-- The classes of the tube run in the complement. -/
theorem range_map_tube_le :
    LinearMap.range (map F.tube) ≤ LinearMap.range (map F.incl) := by
  rintro _ ⟨v, rfl⟩
  have : Subsingleton (integralH1 ℂ) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  set s : C(Circle, Cuff) := FundamentalGroup.sliceLeft (⟨1, by simp⟩ : ↥(({0} : Set ℂ)ᶜ))
  refine ⟨map (F.cuffToComplement.comp s) (map (ContinuousMap.fst : C(Circle × ℂ, Circle)) v), ?_⟩
  have h : map (FundamentalGroup.sliceLeft (1 : ℂ) : C(Circle, Circle × ℂ))
        (map (ContinuousMap.fst : C(Circle × ℂ, Circle)) v) +
      map (FundamentalGroup.sliceRight (1 : Circle) : C(ℂ, Circle × ℂ))
        (map (ContinuousMap.snd : C(Circle × ℂ, ℂ)) v) = v := eq_slice_add_slice 1 1 v
  rw [Subsingleton.elim (map (ContinuousMap.snd : C(Circle × ℂ, ℂ)) v) 0, map_zero, add_zero] at h
  rw [← map_comp_apply, show F.incl.comp (F.cuffToComplement.comp s) =
    F.tube.comp (FundamentalGroup.sliceLeft (1 : ℂ)) from
      ContinuousMap.ext fun z => F.incl_cuffToComplement _, map_comp_apply, h]

variable [PathConnectedSpace Z]

/-- The classes of the complement reach all classes. -/
theorem surjective_map_incl : Surjective (map F.incl) := by
  rw [← LinearMap.range_eq_top]
  have hW : IsPathConnected (range F.incl ∩ range F.tube) := by
    have hP : IsPathConnected (({0} : Set ℂ)ᶜ) :=
      isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
    have : PathConnectedSpace ↥(({0} : Set ℂ)ᶜ) := isPathConnected_iff_pathConnectedSpace.1 hP
    have e : range F.incl ∩ range F.tube = range fun p : Cuff => F.tube (p.1, p.2.1) := by
      refine Subset.antisymm ?_ ?_
      · rintro x ⟨⟨z, hz⟩, q, rfl⟩
        obtain ⟨p, -, hp⟩ := F.isMayerVietorisSquare.exists_of_eq z q hz
        exact ⟨p, congrArg F.tube hp⟩
      · rintro _ ⟨p, rfl⟩
        exact ⟨⟨_, F.incl_cuffToComplement p⟩, mem_range_self _⟩
    rw [e]
    exact isPathConnected_range (F.tube.continuous.comp (by fun_prop))
  have h := range_map_sup_range_map_eq_top F.isOpenEmbedding_incl F.isOpenEmbedding_tube (by
    rw [F.range_incl]
    refine eq_univ_of_forall fun x => (em _).symm.imp_right ?_
    rintro ⟨z, rfl⟩
    exact mem_range_self _) hW
  rwa [sup_eq_left.2 F.range_map_tube_le] at h

omit [PathConnectedSpace Z] in
/-- Exactly the multiples of the meridian vanish in the space. -/
theorem map_incl_eq_zero_iff (x : integralH1 Z) :
    map F.incl x = 0 ↔ x ∈ zmultiples F.meridianClass := by
  have hP : IsPathConnected (({0} : Set ℂ)ᶜ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have : PathConnectedSpace ↥(({0} : Set ℂ)ᶜ) := isPathConnected_iff_pathConnectedSpace.1 hP
  have hex : map F.incl x = map F.tube 0 ↔
      ∃ z, map F.cuffToComplement z = x ∧ map cuffToTube z = 0 :=
    F.isMayerVietorisSquare.map_eq_map_iff (M := ModuleCat.of ℤ (ULift.{0} ℤ)) 1 x 0
  rw [map_zero] at hex
  constructor
  · intro hx
    obtain ⟨z, rfl, hz⟩ := hex.1 hx
    have h : map (FundamentalGroup.sliceLeft
          (⟨1, by simp⟩ : ↥(({0} : Set ℂ)ᶜ)) : C(Circle, Cuff))
          (map (ContinuousMap.fst : C(Cuff, Circle)) z) +
        map (FundamentalGroup.sliceRight (1 : Circle) : C(↥(({0} : Set ℂ)ᶜ), Cuff))
          (map (ContinuousMap.snd : C(Cuff, ↥(({0} : Set ℂ)ᶜ))) z) = z :=
      eq_slice_add_slice 1 _ z
    have h₁ : map (ContinuousMap.fst : C(Cuff, Circle)) z = 0 := by
      rw [show (ContinuousMap.fst : C(Cuff, Circle)) =
        (ContinuousMap.fst : C(Circle × ℂ, Circle)).comp cuffToTube from rfl, map_comp_apply, hz,
        map_zero]
    obtain ⟨w, hw⟩ := surjective_map_of_comp_homotopic_id homotopic_circleToPunctured
      (map (ContinuousMap.snd : C(Cuff, ↥(({0} : Set ℂ)ᶜ))) z)
    obtain ⟨k, rfl⟩ := exists_zsmul_windingOne w
    rw [h₁, map_zero, zero_add, ← hw, ← map_comp_apply, map_zsmul] at h
    refine ⟨k, ?_⟩
    show k • map F.meridian windingOne = map F.cuffToComplement z
    rw [← h, map_zsmul, ← map_comp_apply, cuffToComplement_meridian]
  · rintro ⟨k, rfl⟩
    refine hex.2 ⟨k • map ((FundamentalGroup.sliceRight (1 : Circle)).comp circleToPunctured)
      windingOne, ?_, ?_⟩
    · rw [map_zsmul, ← map_comp_apply, cuffToComplement_meridian]
      rfl
    · rw [map_zsmul, ← map_comp_apply,
        show cuffToTube.comp ((FundamentalGroup.sliceRight (1 : Circle)).comp circleToPunctured) =
          (FundamentalGroup.sliceRight (1 : Circle) : C(ℂ, Circle × ℂ)).comp
            ⟨fun θ : Circle => (θ : ℂ), by fun_prop⟩ from rfl]
      rw [show map ((FundamentalGroup.sliceRight (1 : Circle) : C(ℂ, Circle × ℂ)).comp
        ⟨fun θ : Circle => (θ : ℂ), by fun_prop⟩) windingOne = 0 from
          map_eq_zero_of_contractibleSpace _ _ _ one_ne_zero _]
      exact zsmul_zero _

/-- **The order of a filling** is the index of the meridian. -/
theorem firstHomologyOrder_eq_index :
    Manifold3.firstHomologyOrder A = (zmultiples F.meridianClass).index := by
  have hker : (map F.incl).toAddMonoidHom.ker = zmultiples F.meridianClass :=
    AddSubgroup.ext fun x => F.map_incl_eq_zero_iff x
  rw [← hker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    F.surjective_map_incl).toEquiv).symm

omit [PathConnectedSpace Z] in
/-- **The exterior is infinite in homology** when the second homology of the space is torsion. -/
theorem infinite (F : TubeFilling A Z)
    (h₂ : ∀ x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of A), ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) :
    Infinite (integralH1 Z) := by
  refine not_finite_iff_infinite.1 fun hfin => ?_
  set s : C(Circle, Cuff) := (FundamentalGroup.sliceRight (1 : Circle)).comp circleToPunctured
  set n : ℕ := Nat.card (integralH1 Z)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have ha : map F.cuffToComplement ((n : ℤ) • map s windingOne) = 0 := by
    rw [natCast_zsmul, map_nsmul]
    exact card_nsmul_eq_zero'
  have hb : map cuffToTube ((n : ℤ) • map s windingOne) = 0 := by
    rw [map_zsmul, ← map_comp_apply, show cuffToTube.comp s =
      (FundamentalGroup.sliceRight (1 : Circle) : C(ℂ, Circle × ℂ)).comp
        ⟨fun θ : Circle => (θ : ℂ), by fun_prop⟩ from rfl,
      show map ((FundamentalGroup.sliceRight (1 : Circle) : C(ℂ, Circle × ℂ)).comp
        ⟨fun θ : Circle => (θ : ℂ), by fun_prop⟩) windingOne = 0 from
          map_eq_zero_of_contractibleSpace _ _ _ one_ne_zero _]
    exact zsmul_zero _
  obtain ⟨x, hx⟩ := (F.isMayerVietorisSquare.exists_δ_apply_eq_iff
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) 1 _).2 ⟨ha, hb⟩
  obtain ⟨r, hr, hrx⟩ := h₂ x
  have h := congrArg (map (puncturedToCircle.comp
    (ContinuousMap.snd : C(Cuff, ↥(({0} : Set ℂ)ᶜ)))))
      (show r • ((n : ℤ) • map s windingOne) = 0 by rw [← hx, ← map_zsmul, hrx, map_zero])
  rw [map_zsmul, map_zsmul, map_zero, ← map_comp_apply,
    show (puncturedToCircle.comp (ContinuousMap.snd : C(Cuff, ↥(({0} : Set ℂ)ᶜ)))).comp s =
      ContinuousMap.id Circle from puncturedToCircle_comp, integralH1.map_id, LinearMap.id_apply,
    smul_smul] at h
  exact mul_ne_zero hr (by exact_mod_cast hn) (eq_zero_of_zsmul_windingOne h)

end TubeFilling

open _root_.AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology in
/-- The second homology of an oriented rational homology sphere is torsion. -/
theorem exists_zsmul_eq_zero_homology_two {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  have := hM.subsingleton_singularCohomologyB_two M.orientation
  have := subsingleton_singularHomology_rat (X := M.carrier) 2
  set e := singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
    (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm 2 M.carrier
  obtain ⟨n, hn, hnz⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero
    (z := e.symm x) (Subsingleton.elim _ _)
  exact ⟨n, hn, e.symm.injective (by rw [map_zsmul, hnz, map_zero])⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
