import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.CellFiniteness
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.FinitePieces
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.TowerMaps

/-!
# Resolutions with finitely many cells in each degree

Over a Noetherian `ℚ`-algebra let `R` be a connective commutative dg algebra whose homology of
degree zero is an algebra of finite type and whose homology of every degree is a finitely generated
module over it.  A map from a connective algebra of finite type to `R` extends to a map from a tower
of cell extensions with finitely many cells in each degree which is bijective on homology: the cells
of degree `m` reach the classes of `R` of degree `m` and kill the classes of degree `m - 1` that
vanish in `R`, and finitely many suffice because the stages have finitely generated pieces.

* `FurtherNotions.LocallyFiniteType.IsFiniteStage.exists_cells`: the cells of one degree.
* `FurtherNotions.LocallyFiniteType.exists_finite_cellTower`: the resolution.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] {Q R : CommDGAlgCat.{u} k}

/-- Every homology class of degree `i` of the target comes from the source. -/
def HitsHomology (q : Q ⟶ R) (i : ℤ) : Prop :=
  ∀ r ∈ R.obj.deg i, R.obj.d r = 0 → ∃ x ∈ Q.obj.deg i, Q.obj.d x = 0 ∧
    ∃ w ∈ R.obj.deg (i + 1), q.hom.toAlgHom x + R.obj.d w = r

/-- In degree zero finitely many cycles suffice to reach all classes, if `H₀` is of finite type. -/
theorem exists_finset_hitsHomology_zero (h : Algebra.FiniteType k R.zeroHomology) :
    ∃ Y : Finset R.obj.carrier, (∀ y ∈ Y, y ∈ R.obj.deg 0 ∧ R.obj.d y = 0) ∧
      ∀ {Q : CommDGAlgCat.{u} k} (q : Q ⟶ R), (∀ y ∈ Y, ∃ x ∈ Q.obj.deg 0, Q.obj.d x = 0 ∧
        q.hom.toAlgHom x = y) → HitsHomology q 0 := by
  classical
  obtain ⟨t, ht⟩ := h.out
  choose l hl using fun c : R.zeroHomology => Ideal.Quotient.mk_surjective c
  refine ⟨t.image fun c => (l c).1, fun y hy => ?_, fun {Q} q hq r hr hdr => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact (l c).2
  · have hrange : (zeroHomologyMap q).range = ⊤ := by
      refine top_le_iff.1 (ht.ge.trans (Algebra.adjoin_le fun c hc => ?_))
      obtain ⟨x, hx, hdx, e⟩ := hq _ (Finset.mem_image_of_mem _ hc)
      exact ⟨toZeroHomology Q ⟨x, hx, hdx⟩,
        (congrArg (toZeroHomology R) (Subtype.ext e :
          zeroCyclesMap q ⟨x, hx, hdx⟩ = l c)).trans (hl c)⟩
    obtain ⟨c, hc⟩ := (AlgHom.range_eq_top _).1 hrange (toZeroHomology R ⟨r, hr, hdr⟩)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨w, hw, hdw⟩ := toZeroHomology_eq_iff.1 hc.symm
    exact ⟨x.1, x.2.1, x.2.2, w, hw, by rw [hdw]; exact add_sub_cancel _ _⟩

/-- In any degree with finitely generated homology finitely many cycles suffice to reach all
classes, when those of degree zero are reached. -/
theorem exists_finset_hitsHomology {n : ℤ} (h : (DGModule.self R.obj).HasFiniteHomology n) :
    ∃ Y : Finset R.obj.carrier, (∀ y ∈ Y, y ∈ R.obj.deg n ∧ R.obj.d y = 0) ∧
      ∀ {Q : CommDGAlgCat.{u} k} (q : Q ⟶ R), HitsHomology q 0 → (∀ y ∈ Y, ∃ x ∈ Q.obj.deg n,
        Q.obj.d x = 0 ∧ q.hom.toAlgHom x = y) → HitsHomology q n := by
  obtain ⟨s, hs, hgen⟩ := h
  refine ⟨s, fun y hy => hs hy, fun {Q} q hq₀ hq r hr hdr => ?_⟩
  obtain ⟨(p : R.obj.carrier), hp, b, ⟨(w : R.obj.carrier), hw, rfl⟩, rfl⟩ :=
    AddSubgroup.mem_sup.1 (hgen ⟨hr, hdr⟩)
  suffices key : ∃ x ∈ Q.obj.deg n, Q.obj.d x = 0 ∧ ∃ v ∈ R.obj.deg (n + 1),
      q.hom.toAlgHom x + R.obj.d v = p by
    obtain ⟨x, hx, hdx, v, hv, e⟩ := key
    exact ⟨x, hx, hdx, v + w, add_mem hv hw, by
      rw [map_add, ← add_assoc, e]
      rfl⟩
  clear hr hdr
  induction hp using AddSubgroup.closure_induction with
  | zero =>
    exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by rw [map_zero, map_zero, add_zero]; rfl⟩
  | add p p' _ _ hp hp' =>
    obtain ⟨x, hx, hdx, v, hv, rfl⟩ := hp
    obtain ⟨x', hx', hdx', v', hv', rfl⟩ := hp'
    exact ⟨x + x', add_mem hx hx', by rw [map_add, hdx, hdx', add_zero], v + v', add_mem hv hv', by
      rw [map_add, map_add]
      exact add_add_add_comm _ _ _ _⟩
  | neg p _ hp =>
    obtain ⟨x, hx, hdx, v, hv, rfl⟩ := hp
    exact ⟨-x, neg_mem hx, by rw [map_neg, hdx, neg_zero], -v, neg_mem hv, by
      rw [map_neg, map_neg]
      exact (neg_add _ _).symm⟩
  | mem p hp =>
    obtain ⟨a, ha, hda, y, hy, rfl⟩ := hp
    obtain ⟨x, hx, hdx, rfl⟩ := hq y hy
    obtain ⟨c, hc, hdc, v, hv, rfl⟩ := hq₀ a ha hda
    refine ⟨c * x, by simpa using SetLike.mul_mem_graded hc hx, ?_, v * q.hom.toAlgHom x, ?_, ?_⟩
    · rw [Q.obj.d_mul x hc, hdc, hdx, zero_mul, mul_zero, smul_zero, add_zero]
    · have := SetLike.mul_mem_graded hv (q.hom.map_mem hx)
      rwa [zero_add, add_comm] at this
    · rw [R.obj.d_mul _ hv, ← q.hom.map_d, hdx, map_zero, mul_zero, smul_zero, add_zero, map_mul]
      exact (add_mul _ _ _).symm

/-- A map from a connective algebra of finite type that is onto on homology below degree `m` and
one to one below degree `m - 1`. -/
structure IsFiniteStage (m : ℕ) (q : Q ⟶ R) : Prop where
  connective : ∀ i : ℤ, i < 0 → ∀ a ∈ Q.obj.deg i, a = 0
  finiteType : Algebra.FiniteType k Q.obj.carrier
  hits : ∀ i : ℤ, i < m → HitsHomology q i
  exists_primitive : ∀ i : ℤ, i + 1 < m → ∀ x ∈ Q.obj.deg i, Q.obj.d x = 0 →
    (∃ w ∈ R.obj.deg (i + 1), R.obj.d w = q.hom.toAlgHom x) → ∃ y ∈ Q.obj.deg (i + 1), Q.obj.d y = x

/-- The cycles of a degree whose image bounds. -/
def boundingCycles (q : Q ⟶ R) (i : ℤ) : Submodule (zeroCycles Q) Q.obj.carrier where
  carrier := {x | x ∈ Q.obj.deg i ∧ Q.obj.d x = 0 ∧
    ∃ w ∈ R.obj.deg (i + 1), R.obj.d w = q.hom.toAlgHom x}
  zero_mem' := ⟨zero_mem _, map_zero _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x x' ⟨hx, hdx, w, hw, e⟩ ⟨hx', hdx', w', hw', e'⟩
    exact ⟨add_mem hx hx', by rw [map_add, hdx, hdx', add_zero], w + w', add_mem hw hw', by
      rw [map_add, map_add, e, e']⟩
  smul_mem' := by
    rintro ⟨a, ha, hda⟩ x ⟨hx, hdx, w, hw, e⟩
    refine ⟨?_, ?_, q.hom.toAlgHom a * w, ?_, ?_⟩
    · have := SetLike.mul_mem_graded ha hx
      rwa [zero_add] at this
    · show Q.obj.d (a * x) = 0
      rw [Q.obj.d_mul x ha, hda, hdx, zero_mul, mul_zero, smul_zero, add_zero]
    · simpa using SetLike.mul_mem_graded (q.hom.map_mem ha) hw
    · show _ = q.hom.toAlgHom (a * x)
      rw [R.obj.d_mul _ (q.hom.map_mem ha), ← q.hom.map_d, hda, map_zero, zero_mul, zero_add, e,
        map_mul, Int.negOnePow_zero]
      exact one_smul _ _

/-- A map is bijective on homology if it is so in every degree. -/
theorem isHomologyBijective_of_hitsHomology {q : Q ⟶ R} (h : ∀ i, HitsHomology q i)
    (h' : ∀ i, ∀ x ∈ Q.obj.deg i, Q.obj.d x = 0 →
      (∃ w ∈ R.obj.deg (i + 1), R.obj.d w = q.hom.toAlgHom x) →
        ∃ y ∈ Q.obj.deg (i + 1), Q.obj.d y = x) : IsHomologyBijective q := by
  refine isHomologyBijective_of_bijective_homologyModuleMap q fun n => ⟨?_, fun c => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := Q) n c
    rw [homologyModuleMap_toHomologyModule] at hc
    obtain ⟨w, hw, e⟩ := (toHomologyModule_eq_zero_iff _).1 hc
    obtain ⟨y, hy, e⟩ := h' n z.1 z.2.1 z.2.2 ⟨w, hw, e⟩
    exact (toHomologyModule_eq_zero_iff z).2 ⟨y, hy, e⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := R) n c
    obtain ⟨x, hx, hdx, w, hw, e⟩ := h n z.1 z.2.1 z.2.2
    refine ⟨toHomologyModule Q n ⟨x, hx, hdx⟩, ?_⟩
    rw [homologyModuleMap_toHomologyModule, eq_comm, ← sub_eq_zero, ← map_sub]
    exact (toHomologyModule_eq_zero_iff _).2 ⟨w, hw, eq_sub_of_add_eq' e⟩

variable [Algebra ℚ k]

/-- **The next cells** of a resolution by algebras of finite type. -/
theorem IsFiniteStage.exists_cells [IsNoetherianRing k] (hR₀ : Algebra.FiniteType k R.zeroHomology)
    (hR : ∀ n, (DGModule.self R.obj).HasFiniteHomology n) {m : ℕ} {q : Q ⟶ R}
    (h : IsFiniteStage m q) :
    ∃ (ι : Type u) (_ : Finite ι) (z : ι → Q.obj.carrier) (hz : ∀ i, z i ∈ Q.obj.deg ((m : ℤ) - 1))
      (hdz : ∀ i, Q.obj.d (z i) = 0)
      (q' : (CellExtension.ofCycles Q (fun _ => m) z hz hdz).total ⟶ R),
      (CellExtension.ofCycles Q (fun _ => m) z hz hdz).incl ≫ q' = q ∧
        IsFiniteStage (m + 1) q' := by
  classical
  obtain ⟨Y, hY, hYq⟩ : ∃ Y : Finset R.obj.carrier, (∀ y ∈ Y, y ∈ R.obj.deg m ∧ R.obj.d y = 0) ∧
      ∀ {Q : CommDGAlgCat.{u} k} (q : Q ⟶ R), (m ≠ 0 → HitsHomology q 0) →
        (∀ y ∈ Y, ∃ x ∈ Q.obj.deg m, Q.obj.d x = 0 ∧ q.hom.toAlgHom x = y) → HitsHomology q m := by
    rcases eq_or_ne m 0 with rfl | hm
    · obtain ⟨Y, hY, h⟩ := exists_finset_hitsHomology_zero hR₀
      exact ⟨Y, hY, fun q _ => h q⟩
    · obtain ⟨Y, hY, h⟩ := exists_finset_hitsHomology (hR m)
      exact ⟨Y, hY, fun q h₀ => h q (h₀ hm)⟩
  obtain ⟨Z, hZ⟩ := fg_of_finiteType h.connective h.finiteType (boundingCycles q (m - 1)) (m - 1)
    fun x hx => hx.1
  have hZ' : ∀ x ∈ Z, x ∈ boundingCycles q (m - 1) := fun x hx => hZ ▸ Submodule.subset_span hx
  choose w hw hdw using fun x : Z => (hZ' x.1 x.2).2.2
  let ι := Y ⊕ Z
  let z : ι → Q.obj.carrier := Sum.elim (fun _ => 0) Subtype.val
  have hz : ∀ i, z i ∈ Q.obj.deg ((m : ℤ) - 1) := by
    rintro (i | i)
    exacts [zero_mem _, (hZ' i.1 i.2).1]
  have hdz : ∀ i, Q.obj.d (z i) = 0 := by
    rintro (i | i)
    exacts [map_zero _, (hZ' i.1 i.2).2.1]
  let y : ι → R.obj.carrier := Sum.elim Subtype.val w
  have hy : ∀ i, y i ∈ R.obj.deg (m : ℤ) := by
    rintro (i | i)
    · exact (hY i.1 i.2).1
    · have := hw i
      rwa [sub_add_cancel] at this
  have hdy : ∀ i, R.obj.d (y i) = q.hom.toAlgHom (z i) := by
    rintro (i | i)
    exacts [(hY i.1 i.2).2.trans (map_zero _).symm, hdw i]
  let E := CellExtension.ofCycles Q (fun _ : ι => m) z hz hdz
  let q' : E.total ⟶ R := CellExtension.liftCycles (fun _ : ι => m) z hz hdz q hy hdy
  have hq' : E.incl ≫ q' = q := CellExtension.incl_liftCycles _ _ _ _ _ _ _
  have hq'' : ∀ x, q'.hom.toAlgHom (E.incl.hom.toAlgHom x) = q.hom.toAlgHom x := fun x =>
    congrArg (fun f : Q ⟶ R => f.hom.toAlgHom x) hq'
  have hgen : ∀ i, q'.hom.toAlgHom (E.gen i) = y i := CellExtension.liftCycles_gen _ _ _ _ _ _ _
  have hits : ∀ i : ℤ, i < m → HitsHomology q' i := fun i hi r hr hdr => by
    obtain ⟨x, hx, hdx, v, hv, e⟩ := h.hits i hi r hr hdr
    exact ⟨E.incl.hom.toAlgHom x, E.incl.hom.map_mem hx,
      by rw [← E.incl.hom.map_d, hdx, map_zero], v, hv, by rw [hq'', e]⟩
  refine ⟨ι, inferInstance, z, hz, hdz, q', hq', CellExtension.eq_zero_of_neg E h.connective,
    finiteType_total E h.connective h.finiteType, fun i hi => ?_,
    fun i hi x hx hdx hwx => ?_⟩
  · rcases lt_or_eq_of_le (show i ≤ m by push_cast at hi; omega) with hi | rfl
    · exact hits i hi
    refine hYq q' (fun hm => hits 0 (by positivity)) fun y hy =>
      ⟨E.gen (Sum.inl ⟨y, hy⟩), E.gen_mem _, ?_, hgen _⟩
    exact (CellExtension.ofCycles_d_gen _ _ _ _ _).trans (map_zero _)
  obtain ⟨b, hb, rfl⟩ := exists_incl_eq E h.connective (m := m) (fun _ => le_rfl)
    (by push_cast at hi; omega) hx
  have hdb : Q.obj.d b = 0 := incl_injective E
    (by rw [E.incl.hom.map_d, hdx, map_zero])
  rw [hq''] at hwx
  rcases lt_or_eq_of_le (show i + 1 ≤ m by push_cast at hi; omega) with hi | hi
  · obtain ⟨c, hc, rfl⟩ := h.exists_primitive i hi b hb hdb hwx
    exact ⟨E.incl.hom.toAlgHom c, E.incl.hom.map_mem hc, (E.incl.hom.map_d c).symm⟩
  obtain rfl : i = m - 1 := by omega
  have hbK : b ∈ Submodule.span (zeroCycles Q) (Z : Set Q.obj.carrier) := hZ ▸ ⟨hb, hdb, hwx⟩
  clear hx hdx hb hdb hwx
  rw [sub_add_cancel]
  induction hbK using Submodule.span_induction with
  | mem x hx => exact ⟨E.gen (Sum.inr ⟨x, hx⟩), E.gen_mem _, CellExtension.ofCycles_d_gen _ _ _ _ _⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, hc, e⟩ := hx
    obtain ⟨c', hc', e'⟩ := hx'
    exact ⟨c + c', add_mem hc hc', by rw [map_add, map_add, e, e']⟩
  | smul a x _ hx =>
    obtain ⟨c, hc, e⟩ := hx
    have ha := E.incl.hom.map_mem a.2.1
    refine ⟨E.incl.hom.toAlgHom a.1 * c, ?_, ?_⟩
    · have := SetLike.mul_mem_graded ha hc
      rwa [zero_add] at this
    · rw [E.total.obj.d_mul c ha, ← E.incl.hom.map_d, a.2.2, map_zero, zero_mul, zero_add, e,
        Int.negOnePow_zero]
      exact (one_smul _ _).trans (map_mul E.incl.hom.toAlgHom a.1 x).symm

/-- **Resolutions by finitely many cells in each degree.** -/
theorem exists_finite_cellTower [IsNoetherianRing k] (hR₀ : Algebra.FiniteType k R.zeroHomology)
    (hR : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
    (hR' : ∀ i : ℤ, i < 0 → ∀ a ∈ R.obj.deg i, a = 0) (q : Q ⟶ R)
    (hQ : ∀ i : ℤ, i < 0 → ∀ a ∈ Q.obj.deg i, a = 0) (hk : Algebra.FiniteType k Q.obj.carrier) :
    ∃ (T : CellTower.{u} Q) (p : T.extension.total ⟶ R), IsHomologyBijective p ∧
      ∀ m, Finite (T.Cell (T.stage m).state) := by
  have hq : IsFiniteStage 0 q := ⟨hQ, hk,
    fun i hi r hr _ => ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by
      rw [hR' i hi r hr, map_zero, map_zero, add_zero]⟩,
    fun i hi x hx _ _ => ⟨0, zero_mem _, by
      rw [hQ i (by push_cast at hi; omega) x hx, map_zero]⟩⟩
  choose ι hι z hz hdz next hnext hst using
    fun (m : ℕ) (Q : CommDGAlgCat.{u} k) (s : {q : Q ⟶ R // IsFiniteStage m q}) =>
      s.2.exists_cells hR₀ hR
  let T : CellTower.{u} Q :=
    { State := fun m Q => {q : Q ⟶ R // IsFiniteStage m q}
      base := ⟨q, hq⟩
      Cell := fun {m Q} s => ι m Q s
      cycle := fun {m Q} s => z m Q s
      cycle_mem := fun {m Q} s => hz m Q s
      d_cycle := fun {m Q} s => hdz m Q s
      next := fun {m Q} s => ⟨next m Q s, hst m Q s⟩ }
  have hT : ∀ m, IsFiniteStage m (T.stage m).state.1 := fun m => (T.stage m).state.2
  obtain ⟨p, hp⟩ := exists_desc T (fun m => (T.stage m).state.1)
    fun m => hnext m _ (T.stage m).state
  have hp' : ∀ m x, p.hom.toAlgHom (T.emb m x) = (T.stage m).state.1.hom.toAlgHom x := fun m x =>
    congrArg (fun f : (T.stage m).R ⟶ R => f.hom.toAlgHom x) (hp m)
  refine ⟨T, p, isHomologyBijective_of_hitsHomology (fun i r hr hdr => ?_) fun i a ha hda hwa => ?_,
    fun m => hι m _ (T.stage m).state⟩
  · obtain ⟨x, hx, hdx, w, hw, e⟩ := (hT (i + 1).toNat).hits i (by omega) r hr hdr
    exact ⟨T.emb _ x, T.emb_mem _ hx, (T.d_emb _ x).trans ((congrArg _ hdx).trans (map_zero _)),
      w, hw, by rw [hp', e]⟩
  · rcases lt_or_ge i 0 with hi | hi
    · exact ⟨0, zero_mem _, by rw [map_zero, CellExtension.eq_zero_of_neg T.extension hQ i hi a ha]⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hx : T.emb (j + 2) (T.retract (j + 2) a) = a := by
      obtain ⟨y, rfl⟩ := T.range_emb_mono (Nat.le_succ (j + 1)) ⟨_, T.emb_retract hQ ha⟩
      exact congrArg (T.emb (j + 2)) (T.retract_emb (j + 2) y)
    have hdx : (T.stage (j + 2)).R.obj.d (T.retract (j + 2) a) = 0 := by
      exact (T.retract_emb (j + 2) _).symm.trans ((congrArg (T.retract (j + 2))
        ((T.d_emb (j + 2) _).symm.trans ((congrArg _ hx).trans hda))).trans (map_zero _))
    obtain ⟨y, hy, e⟩ := (hT (j + 2)).exists_primitive j (by push_cast; omega) (T.retract (j + 2) a)
      (CellExtension.algLift_mem (E := T.extension) _ (T.stageIncl (j + 2)).hom.map_mem
        (T.retractValue_mem (j + 2)) ha) hdx (by rwa [← hp', hx])
    exact ⟨T.emb _ y, T.emb_mem _ hy, by rw [T.d_emb, e, hx]⟩

end FurtherNotions.LocallyFiniteType
