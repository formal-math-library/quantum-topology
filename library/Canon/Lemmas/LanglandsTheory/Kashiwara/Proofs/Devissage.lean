import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.LanglandsTheory.Kashiwara.BoundedValues
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.StratumTriangle

/-!
# Dévissage of crystals along finitely many cut-out loci

Let `S i`, `O i` be cut out in `W` for `i < n`; the `i`-th piece consists of the points in `S i`
and in `O j` for all `j < i`.  A property of sheaves on a prestack over `W_dR` that holds for zero
objects and is closed under extensions holds for a sheaf without values off the pieces, bounded at
the field points of the `i`-th piece by `m i`, once it holds for the sheaves supported on a single
piece and bounded at all field points by the bound of that piece.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.homologyVanishes_of_subset`: values are zero over a part closed
  under edges once they are zero over its two parts;
* `LanglandsTheory.Kashiwara.CutOut.devissage`: the dévissage.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  MonoidalCategory CartesianMonoidalCategory SSet DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}
  (h : CutOut W S O)

include h

omit [CharZero k] in
/-- The complementary locus contains the points over reduced algebras under its points. -/
theorem CutOut.mem_open_of_hom {a b : W.obj} (φ : a ⟶ b) (ha : IsReduced (W.p.obj a))
    (hb : IsReduced (W.p.obj b)) (haO : a ∈ O) : b ∈ O := by
  obtain ⟨t, ht⟩ := h a ha
  have h₁ := (ht a (𝟙 a) ha).2.1 haO
  rw [W.p.map_id] at h₁
  refine (ht b φ hb).2.2 ?_
  have h₂ := congrArg (Ideal.map (W.p.map φ).hom) h₁
  rw [Ideal.map_top, Ideal.map_span, Set.image_image] at h₂
  exact h₂

omit [CharZero k] in
/-- The points of `W_dR` over the complementary locus are closed under targets of edges. -/
theorem CutOut.deRhamSet_open_closed (a b : (deRham W).points _⦋0⦌) (g : SSet.Edge a b)
    (ha : a ∈ deRhamSet W O) : b ∈ deRhamSet W O :=
  h.mem_open_of_hom (nerve.homEquiv (g.map (deRhamPoints W))) (isReduced_obj_deRhamPoints a)
    (isReduced_obj_deRhamPoints b) ha

variable {U : Prestack k} (t : U ⟶ deRham W)

/-- A point over a field lies over one of the two loci. -/
theorem CutOut.mem_or_mem_of_isField {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {p : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hp : (dgPoints.algebra U).app _ p = algebraVertex R)
    (hR : IsField R.1.zeroHomology) :
    p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S) ∨
      p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O) := by
  obtain ⟨r, c, hc⟩ := h.exists_equations t p
  obtain ⟨hS, hO⟩ := hc p (SSet.Edge.id p)
  have hF : IsField (algebraOf ((dgPoints.algebra U).app _ p)).1.zeroHomology := by
    rw [hp]
    exact hR
  by_contra hne
  rw [not_or, hS, hO, not_forall] at hne
  obtain ⟨⟨i, hi⟩, hspan⟩ := hne
  refine hspan (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ?_)
  obtain ⟨z, hz⟩ := hF.mul_inv_cancel (a := CommDGAlgCat.toZeroHomology _
    (CommDGAlgCat.zeroCyclesMap
      (ClosedSupport.edgeAlgebraMap ((SSet.Edge.id p).map (dgPoints.algebra U))) (c i)))
    fun h0 => hi (h0.symm ▸ IsNilpotent.zero)
  exact ⟨⟨_, z, hz, (hF.mul_comm _ _).trans hz⟩, rfl⟩

/-- **Zero values over a part closed under edges**: a sheaf with zero values over the intersections
of such a part with the two loci has zero values over it. -/
theorem CutOut.homologyVanishes_of_subset (F : (QCoh U : SSet.{u + 1}) _⦋0⦌)
    {Q : Set (U.points _⦋0⦌)} (hQ : ∀ a b, SSet.Edge a b → a ∈ Q → b ∈ Q)
    (hS : ∀ y ∈ dgPointsIn Q, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S) →
      ∀ n a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n)
    (hO : ∀ y ∈ dgPointsIn Q, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O) →
      ∀ n a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ dgPointsIn Q) (n : ℤ) :
    ∀ a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n := by
  let ι := subprestackMap _ hQ
  let G := (underlyingPullback ι).app _ F
  have hmem : ∀ z, (dgPointsMap ι).app _ z ∈ dgPointsIn Q := fun z => by
    rw [← subprestack.dgPointsIso_hom_ι hQ]
    exact (vertex_mem_fullSubcomplex_iff _).1 (((subprestack.dgPointsIso hQ).hom.app _ z).2)
  have hval := fun z => valueTuple_pullback ι F z
  let y' : (InfinityCat.fullSubcomplex (dgPoints U : SSet.{u + 1}) (dgPointsIn Q) :
      SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
  let x := (subprestack.dgPointsIso hQ).inv.app _ y'
  have hx : (dgPointsMap ι).app _ x = y := by
    rw [← subprestack.dgPointsIso_hom_ι hQ]
    exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hQ) _ y')
  have := h.homologyVanishes_valueTuple (ι ≫ t) G (b := n - 1)
    (fun z hz m => (hval z).symm ▸ hS _ (hmem z) hz m)
    (fun z hz m _ => (hval z).symm ▸ hO _ (hmem z) hz m) x (sub_one_lt n)
  rwa [hval x, hx] at this

omit h

variable [HasShift (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh U : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)
  (P : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) → Prop) (hP₀ : ∀ Z, IsZero Z → P Z)
  (hP₂ : ∀ T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    P T.obj₁ → P T.obj₃ → P T.obj₂)

include φ hdist hP₀ hP₂ in
/-- **Dévissage along finitely many cut-out loci.** -/
theorem CutOut.devissage (n : ℕ) (S O : ℕ → Set W.obj) (h : ∀ i < n, CutOut W (S i) (O i))
    (m : ℕ → ℤ) (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))
    (hoff : ∀ y, (∀ i < n, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
      ∀ d a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes d)
    (hpieces : ∀ i < n, ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra U).app _ p = algebraVertex R → IsFieldAlgebra R →
      p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)) →
      (∀ j < i, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j))) →
      ∀ d, m i < d → ∀ a, ((valueTuple U M.as.as p).obj a).toDGModule.HomologyVanishes d)
    (hP : ∀ i < n, ∀ N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}), fieldBound U (m i) N →
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i)),
        ∀ d a, ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes d) →
      (∀ j < i, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)),
        ∀ d a, ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes d) → P N) :
    P M := by
  suffices key : ∀ r l (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})), l + r = n →
      (∀ y, (∀ i < n, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
        ∀ d a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes d) →
      (∀ j < l, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)),
        ∀ d a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes d) →
      (∀ i, l ≤ i → i < n → ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra U).app _ p = algebraVertex R → IsFieldAlgebra R →
        p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)) →
        (∀ j < i, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j))) →
        ∀ d, m i < d → ∀ a, ((valueTuple U M.as.as p).obj a).toDGModule.HomologyVanishes d) →
      P M from
    key n 0 M n.zero_add hoff (fun j hj => absurd hj (Nat.not_lt_zero j))
      fun i _ => hpieces i
  intro r
  induction r with
  | zero =>
    rintro l M rfl hoff hS -
    have hall : ∀ q ≤ l, ∀ y, (∀ i < q,
        y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
        ∀ d a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes d := by
      intro q hq
      induction hq using Nat.decreasingInduction with
      | self => exact hoff
      | of_succ q hq ih =>
        intro y hy d
        refine (h q hq).homologyVanishes_of_subset t M.as.as
          (Q := ⋂ i < q, (Hom.points t).app _ ⁻¹' deRhamSet W (O i)) ?_
          (fun z _ hz => hS q hq z hz) (fun z hz hzO => ih z fun i hi => ?_)
          (Set.mem_iInter₂.2 hy) d
        · intro a b g ha
          simp only [Set.mem_iInter] at ha ⊢
          exact fun i hi => (h i (hi.trans hq)).deRhamSet_open_closed _ _
            (g.map (Hom.points t)) (ha i hi)
        · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
          · exact Set.mem_iInter₂.1 hz i hi
          · exact hzO
    have := quasicategory_dgAlgebra k
    have hdet := (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange U).2.2
    exact hP₀ M ((isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh U) hdet
      M.as.as).2 fun y d => hall 0 (Nat.zero_le _) y (fun i hi => absurd hi (Nat.not_lt_zero i)) d)
  | succ r ih =>
    intro l M hlr hoff hS hpieces
    have hl := h l (by omega)
    obtain ⟨T, hT, rfl, hN₀, hC₀, hN, hC⟩ := hl.exists_triangle t φ hdist M
    -- both outer terms vanish over the loci already treated
    have hSN : ∀ j < l, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)),
        ∀ d a, ((valueTuple U T.obj₁.as.as y).obj a).toDGModule.HomologyVanishes d :=
      fun j hj y hy => hl.homologyVanishes_of_subset t _
        (fun a b g => (h j (by omega)).deRhamSet_closed _ _ (g.map (Hom.points t)))
        (fun z hz hzS d => (hN z hzS d).2 (hS j hj z hz d)) (fun z _ hzO => hN₀ z hzO) hy
    have hSC : ∀ j < l, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)),
        ∀ d a, ((valueTuple U T.obj₃.as.as y).obj a).toDGModule.HomologyVanishes d :=
      fun j hj y hy => hl.homologyVanishes_of_subset t _
        (fun a b g => (h j (by omega)).deRhamSet_closed _ _ (g.map (Hom.points t)))
        (fun z _ hzS => hC₀ z hzS) (fun z hz hzO d => (hC z hzO d).2 (hS j hj z hz d)) hy
    refine hP₂ T hT (hP l (by omega) _ (fun R p hp hR d hd => ?_) hN₀ hSN) (ih (l + 1) _ (by omega)
      (fun y hy d => (hC y (hy l (by omega)) d).2 (hoff y hy d)) (fun j hj => ?_)
      fun i hli hi R p hp hR hpS hpO d hd => ?_)
    · rcases hl.mem_or_mem_of_isField t hp hR.1 with hpS | hpO
      · by_cases hprev : ∀ j < l, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j))
        · exact (hN p hpS d).2 (hpieces l le_rfl (by omega) R p hp hR hpS hprev d hd)
        · push Not at hprev
          obtain ⟨j, hj, hjO⟩ := hprev
          exact hSN j hj p
            (((h j (by omega)).mem_or_mem_of_isField t hp hR.1).resolve_right hjO) d
      · exact hN₀ p hpO d
    · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · exact hSC j hj
      · exact hC₀
    · exact (hC p (hpO l (by omega)) d).2 (hpieces i (by omega) hi R p hp hR hpS hpO d hd)

end LanglandsTheory.Kashiwara

end
