import Canon.Lemmas.DerivedGeometry.ClosedSupport.TorsionBaseChange
import Canon.Lemmas.DerivedGeometry.DGHom.RestrictionComposites
import Canon.Lemmas.DerivedGeometry.DGModule.AcyclicSurjectionLift
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.FibreModel
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleOrthogonal
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Modules torsion at a function, and modules on which it is invertible

Let `a` be a function on a derived affine scheme.  Up to quasi-isomorphism every module is an
extension of a module on which `a` acts invertibly by one whose homology is torsion at `a`, and
there are only null homotopic maps from a torsion module to one on which `a` is invertible.  So the
torsion part is functorial: it is the local cohomology with support in the zeros of `a`.

## Main results

* `DerivedGeometry.DGModule.IsInvertedAt`: multiplication by a function is bijective on homology.
* `DerivedGeometry.IsOddCell.isAcyclic_baseChange_iff`: equivalently, the module vanishes on the
  derived zeros of the function.
* `DerivedGeometry.SemifreeModule.homHomology_eq_zero_of_isTorsionAt`: orthogonality.
* `DerivedGeometry.SemifreeModule.exists_isCellQuotient_isTorsionAt`: the extension.
-/

universe u v

open CategoryTheory CommDGAlgCat

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R M S N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup N] [Module S N] {φ : R →+* S} {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange)
  {a : R} (ha : letI := φ.toAlgebra; IsLocalization.Away a S)

include hg ha

/-- Elements of the base change to a localisation at `a` come from the module up to powers of
`a`. -/
theorem exists_eq_pow_smul (y : N) : ∃ (m : M) (n : ℕ), g m = φ a ^ n • y := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  have : IsLocalizedModule (Submonoid.powers a) g' :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) S g').2 hg
  obtain ⟨⟨m, _, n, rfl⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers a) g' y
  exact ⟨m, n, h.symm.trans (congrArg (· • y) (map_pow φ a n))⟩

/-- Base change to a localisation at `a` is bijective where `a` acts bijectively. -/
theorem bijective_of_bijective_smul (h : Function.Bijective fun m : M => a • m) :
    Function.Bijective g := by
  have hpow (n : ℕ) : Function.Bijective fun m : M => a ^ n • m := by
    have := h.iterate n
    rwa [smul_iterate] at this
  have hu (n : ℕ) : IsUnit (φ a ^ n) :=
    letI := φ.toAlgebra
    (IsLocalization.Away.algebraMap_isUnit (S := S) a).pow n
  refine ⟨(injective_iff_map_eq_zero g).2 fun m hm => ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero hg ha hm
    exact (hpow n).1 (hn.trans (smul_zero _).symm)
  · obtain ⟨m, n, hm⟩ := exists_eq_pow_smul hg ha y
    obtain ⟨m, rfl⟩ := (hpow n).2 m
    refine ⟨m, (hu n).smul_left_cancel.1 ?_⟩
    rw [← hm, ← map_pow]
    exact (g.map_smulₛₗ _ _).symm

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry

open DGModule SemifreeModule

/-- Maps from a semifree module to an acyclic one are null homotopic. -/
theorem SemifreeModule.homHomology_eq_zero_of_isAcyclic {k : Type v} [CommRing k]
    {A : DGAlgCat.{u} k} {F : SemifreeModule A} {V : DGModule A} (hV : V.IsAcyclic) {n : ℤ}
    (x : homHomology F.toDGModule V n) : x = 0 := by
  have hp : IsQuasiIsoMap (0 : homCycles V V 0) := isQuasiIsoMap_of_homology 0
    (fun n y hy => ⟨0, zero_mem _, by simpa using neg_mem (hV n hy)⟩) fun n y hy _ => hV n hy
  refine (SemifreeModule.homComp_bijective (F := F) hp n).1 ?_
  rw [map_zero]
  exact DFunLike.congr_fun (map_zero (homComp _)) x

/-- Multiplication by `f` is bijective on homology. -/
def DGModule.IsInvertedAt {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A)
    (f : A.carrier) : Prop :=
  ∀ n, (∀ y ∈ M.cycles n, ∃ x ∈ M.cycles n, f • x - y ∈ M.boundaries n) ∧
    ∀ x ∈ M.cycles n, f • x ∈ M.boundaries n → x ∈ M.boundaries n

section Cell

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier}
  {e : A.carrier} (h : IsOddCell φ f e) {M : SemifreeModule R}

include h in
/-- The base change along an odd cell over `f` is the cone of `f`. -/
theorem IsOddCell.homologyVanishes_baseChange_iff (n : ℤ) :
    (M.baseChange φ).toDGModule.HomologyVanishes n ↔ ∀ u ∈ M.toDGModule.deg n,
      ∀ v ∈ M.toDGModule.deg (n - 1), M.toDGModule.d u + f • v = 0 → M.toDGModule.d v = 0 →
        ∃ p ∈ M.toDGModule.deg (n + 1), ∃ q ∈ M.toDGModule.deg n,
          M.toDGModule.d p + f • q = u ∧ -M.toDGModule.d q = v := by
  refine ⟨fun ha (u : M.basis →₀ R.carrier) hu (v : M.basis →₀ R.carrier) hv
    (hd : extendD R M.differential u + f • v = 0) (hdv : extendD R M.differential v = 0) => ?_,
    fun ha (w : M.basis →₀ A.carrier) hw => ?_⟩
  · obtain ⟨w, hw, hdw⟩ := mem_boundaries.1 (@ha (combine (φ := φ) (e := e) u v)
      ⟨fun i => h.combine_mem M.degree hu hv i,
      ((h.extendD_baseChange_combine u v).trans ((congrArg₂ (combine (φ := φ) (e := e)) hd
        ((congrArg Neg.neg hdv).trans neg_zero)).trans
          (h.finsupp_ext (by rw [h.fstMap_combine, map_zero])
            (by rw [h.sndMap_combine, map_zero]) : combine (φ := φ) (e := e) 0 0 = 0)))⟩)
    refine ⟨h.fstMap w, fun i => h.fst_mem (hw i), h.sndMap w, fun i => ?_, ?_, ?_⟩
    · have := h.snd_mem (show (show M.basis →₀ A.carrier from w) i ∈
        A.deg (n + 1 - M.degree i) from hw i)
      rwa [show n + 1 - M.degree i - 1 = n - M.degree i by ring] at this
    · exact ((h.fstMap_extendD M.differential w).symm.trans (congrArg h.fstMap hdw)).trans
        (h.fstMap_combine _ _)
    · exact ((h.sndMap_extendD M.differential w).symm.trans (congrArg h.sndMap hdw)).trans
        (h.sndMap_combine _ _)
  · have hdw : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _)) w = 0 :=
      hw.2
    have e₁ := congrArg h.fstMap hdw
    rw [h.fstMap_extendD, map_zero] at e₁
    have e₂ := congrArg h.sndMap hdw
    rw [h.sndMap_extendD, map_zero, neg_eq_zero] at e₂
    obtain ⟨p, hp, q, hq, h₁, h₂⟩ := ha (h.fstMap w) (fun i => h.fst_mem (hw.1 i)) (h.sndMap w)
      (fun i => by
        have := h.snd_mem (show w i ∈ A.deg (n - M.degree i) from hw.1 i)
        rwa [sub_right_comm] at this) e₁ e₂
    exact mem_boundaries.2 ⟨combine (φ := φ) (e := e) p q, fun i => h.combine_mem M.degree hp
      (fun i => by rw [add_sub_cancel_right]; exact hq i) i,
      (h.extendD_baseChange_combine p q).trans (h.finsupp_ext
        ((h.fstMap_combine _ _).trans h₁) ((h.sndMap_combine _ _).trans h₂))⟩

include h in
/-- The base change along an odd cell over `f` is acyclic exactly when `f` is bijective on the
homology. -/
theorem IsOddCell.isAcyclic_baseChange_iff :
    (M.baseChange φ).toDGModule.IsAcyclic ↔ M.toDGModule.IsInvertedAt f := by
  refine (forall_congr' h.homologyVanishes_baseChange_iff).trans ?_
  generalize M.toDGModule = N
  have hf (x : N.carrier) : N.d (f • x) = f • N.d x := by
    rw [N.d_smul x h.base_mem, h.d_base, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul]
  have hm {n : ℤ} {x : N.carrier} (hx : x ∈ N.deg n) : f • x ∈ N.deg n := by
    simpa using N.smul_mem h.base_mem hx
  constructor
  · refine fun ha n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨p, hp, q, hq, h₁, h₂⟩ := ha n y hy.1 0 (zero_mem _)
        (by rw [smul_zero, add_zero]; exact hy.2) (map_zero _)
      exact ⟨q, ⟨hq, neg_eq_zero.1 h₂⟩, mem_boundaries.2 ⟨-p, neg_mem hp, by
        rw [map_neg, ← h₁]; abel⟩⟩
    · obtain ⟨u, hu, hdu⟩ := mem_boundaries.1 hb
      obtain ⟨p, hp, q, hq, h₁, h₂⟩ := ha (n + 1) u hu (-x)
        (by rw [add_sub_cancel_right]; exact neg_mem hx.1)
        (by rw [smul_neg, hdu, add_neg_cancel]) (by rw [map_neg, (mem_cycles.1 hx).2, neg_zero])
      exact mem_boundaries.2 ⟨q, hq, neg_injective h₂⟩
  · intro ha n u hu v hv hd hdv
    obtain ⟨w, hw, rfl⟩ := mem_boundaries.1 ((ha (n - 1)).2 v ⟨hv, hdv⟩
      (mem_boundaries.2 ⟨-u, by rw [sub_add_cancel]; exact neg_mem hu,
        (map_neg _ _).trans (neg_eq_of_add_eq_zero_right hd)⟩))
    rw [sub_add_cancel] at hw
    obtain ⟨x, hx, hxu⟩ := (ha n).1 (u + f • w) (mem_cycles.2 ⟨add_mem hu (hm hw), by
      rw [map_add, hf, hd]⟩)
    obtain ⟨y, hy, hdy⟩ := mem_boundaries.1 hxu
    refine ⟨-y, neg_mem hy, x - w, sub_mem hx.1 hw, ?_, ?_⟩
    · rw [map_neg, hdy, smul_sub]
      abel
    · rw [map_sub, (mem_cycles.1 hx).2, zero_sub, neg_neg]

end Cell

section Comm

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M : DGModule R.obj}

/-- A function is bijective on homology exactly when its class acts bijectively. -/
theorem DGModule.isInvertedAt_iff_bijective {a : zeroCycles R} :
    M.IsInvertedAt a.1 ↔
      ∀ n, Function.Bijective fun c : M.homology n => CommDGAlgCat.toZeroHomology R a • c := by
  have h₀ {n : ℤ} (x : M.cycles n) :
      (QuotientAddGroup.mk x : M.homology n) = 0 ↔ x.1 ∈ M.boundaries n :=
    QuotientAddGroup.eq_zero_iff x
  have h₁ {n : ℤ} (x y : M.cycles n) : CommDGAlgCat.toZeroHomology R a •
      (QuotientAddGroup.mk x : M.homology n) = QuotientAddGroup.mk y ↔
        a.1 • x.1 - y.1 ∈ M.boundaries n :=
    QuotientAddGroup.eq_iff_sub_mem
  refine forall_congr' fun n => and_comm.trans (and_congr ?_ ⟨fun h c => ?_, fun h y hy => ?_⟩)
  · refine Iff.trans ⟨fun h c hc => ?_, fun h x hx hb => ?_⟩
      (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom (M.homology n)
        (CommDGAlgCat.toZeroHomology R a))).symm
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact (h₀ x).2 (h x.1 x.2 (by simpa using (h₁ x 0).1 hc))
    · exact (h₀ ⟨x, hx⟩).1 (h _ ((h₁ ⟨x, hx⟩ 0).2 (by simpa using hb)))
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨x, hx, hb⟩ := h y.1 y.2
    exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, (h₁ _ _).2 hb⟩
  · obtain ⟨c, hc⟩ := h (QuotientAddGroup.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨x.1, x.2, (h₁ _ _).1 hc⟩

end Comm

section Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {a : zeroCycles R.1}

omit [Algebra ℚ k] in
/-- Base change to a localisation does not change the modules on which the function is invertible,
up to quasi-isomorphism. -/
theorem DGModule.IsInvertedAt.isQuasiIsoMap_toBaseChangeHom {L : SemifreeModule R.1.obj}
    (hL : L.toDGModule.IsInvertedAt a.1) {S : CommDGAlgCat.{u} k} {φ : R.1 ⟶ S}
    (hφ : IsFlatMap φ) (ha : letI := (zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 a) S.zeroHomology) :
    IsQuasiIsoMap (homCycleOfHom (toBaseChangeHom φ.hom L)) := by
  have hb (n) := (isSemilinearBaseChange_baseChangeHomology hφ L n).bijective_of_bijective_smul ha
    (isInvertedAt_iff_bijective.1 hL n)
  let N := (L.baseChange φ.hom).toDGModule
  refine isQuasiIsoMap_of_homology _ (fun n (y : N.carrier) (hy : y ∈ N.cycles n) => ?_)
    fun n x hx h => ?_
  · obtain ⟨c, hc⟩ := (hb n).2 (QuotientAddGroup.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨x.1, x.2, mem_boundaries.2 ((mk_eq_zero_iff (M := N) _).1 (sub_eq_zero.2 hc))⟩
  · exact mem_boundaries.2 ((mk_eq_zero_iff ⟨x, hx⟩).1 ((hb n).1
      (((mk_eq_zero_iff (M := N) ⟨_, map_mem_cycles (toBaseChangeHom φ.hom L) hx⟩).2
        (mem_boundaries.1 h)).trans (map_zero _).symm)))

/-- **Maps from a module torsion at a function to one on which it is invertible are null
homotopic.** -/
theorem SemifreeModule.homHomology_eq_zero_of_isTorsionAt {P L : SemifreeModule R.1.obj}
    (hP : P.toDGModule.IsTorsionAt a.1) (hL : L.toDGModule.IsInvertedAt a.1) {n : ℤ}
    (x : homHomology P.toDGModule L.toDGModule n) : x = 0 := by
  obtain ⟨S, φ, hφ, ha⟩ := exists_localisation_model R (CommDGAlgCat.toZeroHomology R.1 a)
  refine (homComp_bijective (hL.isQuasiIsoMap_toBaseChangeHom hφ ha) n).1 (Eq.trans ?_
    (map_zero _).symm)
  have hPS : (P.baseChange φ.hom).toDGModule.IsAcyclic :=
    isAcyclic_of_span_eq_top (f := fun _ : Unit => zeroCyclesMap φ a) (by
      rw [Set.range_const, Ideal.span_singleton_eq_top]
      let := (zeroHomologyMap φ).toRingHom.toAlgebra
      exact IsLocalization.Away.algebraMap_isUnit (CommDGAlgCat.toZeroHomology R.1 a))
      fun _ => isTorsionAt_baseChange φ a hP
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact homComp_eq_zero_of_baseChange φ (s := homId P.toDGModule)
    (homHomology_eq_zero_of_isAcyclic hPS _) (zero_add n)
    (homComp (add_zero n) (homClass (homCycleOfHom (toBaseChangeHom φ.hom L))) (homClass c))

end Localisation

/-- A torsion module on which the function is invertible is acyclic. -/
theorem DGModule.IsInvertedAt.isAcyclic {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}
    {a : A.carrier} (ha : a ∈ A.deg 0) (hda : A.d a = 0) {M : DGModule A} (hM : M.IsInvertedAt a)
    (ht : M.IsTorsionAt a) : M.IsAcyclic := fun n z hz => by
  obtain ⟨j, hj⟩ := ht n z hz
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    obtain ⟨hp, hdp⟩ := pow_mem_zero ha hda j
    exact ih ((hM n).2 _ (smul_mem_cycles hp hdp hz) (by rwa [smul_smul, ← pow_succ']))

/-- Base change keeps the modules on which a function is invertible. -/
theorem DGModule.IsInvertedAt.baseChange {k : Type u} [CommRing k] [Algebra ℚ k]
    {R S : CommDGAlgCat.{u} k} {a : zeroCycles R} {M : SemifreeModule R.obj}
    (hM : M.toDGModule.IsInvertedAt a.1) (φ : R ⟶ S) :
    (M.baseChange φ.hom).toDGModule.IsInvertedAt (zeroCyclesMap φ a).1 := by
  refine (oneCell_isOddCell (zeroCyclesMap φ a).2.1
    (zeroCyclesMap φ a).2.2).isAcyclic_baseChange_iff.1 ?_
  have hE := (oneCell_isOddCell a.2.1 a.2.2).isAcyclic_baseChange_iff.2 hM
  have e := congrArg (fun g : R ⟶ (oneCell (zeroCyclesMap φ a).2.1 (zeroCyclesMap φ a).2.2).total =>
    g.hom) (incl_oneCellMap φ a.2.1 a.2.2 (zeroCyclesMap φ a).2.1 (zeroCyclesMap φ a).2.2 rfl)
  rw [SemifreeModule.baseChange_baseChange]
  refine (congrArg (fun g => (M.baseChange g).toDGModule.IsAcyclic) e).mp ?_
  exact (SemifreeModule.baseChange_baseChange M _ _) ▸ fun n z hz =>
    mem_boundaries_baseChange _ _ (fun m x hx => hE m hx) hz

section Fibre

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {a : A.carrier}

/-- The kernel and the cokernel of a map on homology are torsion at `a`. -/
def DGModule.IsIsoAwayFrom {M N : DGModule A} (f : M ⟶ N) (a : A.carrier) : Prop :=
  ∀ n, (∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, ∃ j : ℕ, f.toLinearMap x - a ^ j • y ∈ N.boundaries n) ∧
    ∀ x ∈ M.cycles n, f.toLinearMap x ∈ N.boundaries n → ∃ j : ℕ, a ^ j • x ∈ M.boundaries n

/-- The fibre of a map whose kernel and cokernel on homology are torsion is torsion. -/
theorem SemifreeModule.IsCellQuotient.isTorsionAt {L K P : SemifreeModule A}
    {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
    {e : P.basis → K.basis} (hq : IsCellQuotient i q h e) (ha : a ∈ A.deg 0) (hda : A.d a = 0)
    (hqa : IsIsoAwayFrom q a) : L.toDGModule.IsTorsionAt a := by
  have hzero (t) : q.toLinearMap (i.toLinearMap t) = 0 :=
    congrArg (fun f : L.toDGModule ⟶ P.toDGModule => f.toLinearMap t) hq.incl_comp_proj
  intro n z hz
  obtain ⟨j, hj⟩ := (hqa n).2 _ (map_mem_cycles i hz) (by rw [hzero]; exact zero_mem _)
  obtain ⟨w, hw, hdw⟩ := mem_boundaries.1 hj
  obtain ⟨x, hx, l, hl⟩ := (hqa (n + 1)).1 (q.toLinearMap w) (mem_cycles.2 ⟨q.map_mem hw, by
    rw [← q.map_d, hdw, map_smul, hzero, smul_zero]⟩)
  obtain ⟨y, hy, hdy⟩ := mem_boundaries.1 hl
  obtain ⟨y, hyd, rfl⟩ := hq.exists_proj_eq hy
  obtain ⟨hal, hdal⟩ := pow_mem_zero ha hda l
  obtain ⟨c, hc, hcw⟩ := hq.exists_eq_incl_apply (n := n + 1)
    (x := a ^ l • w + K.toDGModule.d y - x)
    (by rw [map_sub, map_add, map_smul, q.map_d, hdy]; abel)
    (sub_mem (add_mem (by simpa using K.toDGModule.smul_mem hal hw)
      (by simpa using K.toDGModule.d_mem hyd)) hx.1)
  refine ⟨l + j, mem_boundaries.2 ⟨c, hc, hq.incl_injective ?_⟩⟩
  refine (i.map_d c).trans (Eq.trans ?_ (i.toLinearMap.map_smul (a ^ (l + j)) z).symm)
  rw [hcw, map_sub, map_add, K.toDGModule.d_d, add_zero, (mem_cycles.1 hx).2, sub_zero,
    K.toDGModule.d_smul _ hal, hdal, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
    one_smul, hdw, pow_add, mul_smul]

end Fibre

section Transfer

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {a : A.carrier} (ha : a ∈ A.deg 0)
  (hda : A.d a = 0) {M N P : DGModule A} {f : M ⟶ N} {g : N ⟶ P}

include ha hda

/-- Quasi-isomorphic modules are inverted at the same functions. -/
theorem DGModule.IsInvertedAt.of_quasiIsomorphisms (hf : quasiIsomorphisms A f)
    (hN : N.IsInvertedAt a) : M.IsInvertedAt a := by
  refine fun n => ⟨fun y hy => ?_, fun x hx hb => (hf n).2 x hx ((hN n).2 _ (map_mem_cycles f hx)
    (by rw [← map_smul]; exact map_mem_boundaries f hb))⟩
  obtain ⟨z, hz, hzy⟩ := (hN n).1 _ (map_mem_cycles f hy)
  obtain ⟨x, hx, hxz⟩ := (hf n).1 z hz
  refine ⟨x, hx, (hf n).2 _ (sub_mem (smul_mem_cycles ha hda hx) hy) ?_⟩
  have h := add_mem (smul_mem_boundaries ha hda hxz) hzy
  rwa [smul_sub, sub_add_sub_cancel, ← map_smul, ← map_sub] at h

/-- A map that followed by a quasi-isomorphism is an isomorphism away from a function is one. -/
theorem DGModule.IsIsoAwayFrom.of_postcomp (hg : quasiIsomorphisms A g)
    (h : IsIsoAwayFrom (f ≫ g) a) : IsIsoAwayFrom f a := by
  refine fun n => ⟨fun y hy => ?_, fun x hx hb => (h n).2 x hx (map_mem_boundaries g hb)⟩
  obtain ⟨x, hx, j, hj⟩ := (h n).1 _ (map_mem_cycles g hy)
  obtain ⟨hp, hdp⟩ := pow_mem_zero ha hda j
  refine ⟨x, hx, j, (hg n).2 _ (sub_mem (map_mem_cycles f hx) (smul_mem_cycles hp hdp hy)) ?_⟩
  rw [map_sub, map_smul]
  exact hj

/-- A map that after a quasi-isomorphism is an isomorphism away from a function is one. -/
theorem DGModule.IsIsoAwayFrom.of_precomp (hf : quasiIsomorphisms A f)
    (h : IsIsoAwayFrom (f ≫ g) a) : IsIsoAwayFrom g a := by
  refine fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, hj⟩ := (h n).1 y hy
    exact ⟨_, map_mem_cycles f hx, hj⟩
  · obtain ⟨y, hy, hyx⟩ := (hf n).1 x hx
    obtain ⟨j, hj⟩ := (h n).2 y hy (by
      have := add_mem (map_mem_boundaries g hyx) hb
      rwa [map_sub, sub_add_cancel] at this)
    obtain ⟨hp, hdp⟩ := pow_mem_zero ha hda j
    refine ⟨j, ?_⟩
    have := sub_mem (map_mem_boundaries f hj) (smul_mem_boundaries hp hdp hyx)
    rwa [map_smul, smul_sub, sub_sub_cancel] at this

end Transfer

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Every module is an extension of one on which a function is invertible by a torsion one.** -/
theorem SemifreeModule.exists_isCellQuotient_isTorsionAt (a : zeroCycles R.1)
    (M : SemifreeModule R.1.obj) :
    ∃ (L K T : SemifreeModule R.1.obj) (h : L.basis → K.basis) (e : T.basis → K.basis)
      (hdeg : ∀ i, K.degree (h i) = L.degree i)
      (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
      (q : K.toDGModule ⟶ T.toDGModule) (s : M.toDGModule ⟶ K.toDGModule),
      IsCellQuotient (mapBasis h hdeg hδ) q h e ∧ quasiIsomorphisms R.1.obj s ∧
        L.toDGModule.IsTorsionAt a.1 ∧ T.toDGModule.IsInvertedAt a.1 := by
  obtain ⟨S, φ, hφ, ha⟩ := exists_localisation_model R (CommDGAlgCat.toZeroHomology R.1 a)
  let N := (M.baseChange φ.hom).toDGModule
  let u : M.toDGModule ⟶ N.restrictScalars φ.hom := toBaseChangeHom φ.hom M
  obtain ⟨T, t, ht⟩ := exists_semifree_resolution (N.restrictScalars φ.hom)
  obtain ⟨f, hf⟩ := ht.exists_lift u
  have hb (n) := isSemilinearBaseChange_baseChangeHomology hφ M n
  have hu : IsIsoAwayFrom u a.1 := fun n => ⟨fun (y : N.carrier) (hy : y ∈ N.cycles n) => by
    obtain ⟨c, j, hj⟩ := (hb n).exists_eq_pow_smul ha (QuotientAddGroup.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    have e : (zeroHomologyMap φ).toRingHom (CommDGAlgCat.toZeroHomology R.1 a) ^ j =
        CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (a ^ j)) :=
      (map_pow _ _ _).symm.trans (congrArg _ (map_pow _ _ _).symm)
    rw [e] at hj
    exact ⟨x.1, x.2, j, mem_boundaries.2 ((mk_eq_zero_iff (M := N) _).1 (sub_eq_zero.2 hj))⟩,
    fun x hx h => by
    obtain ⟨j, hj⟩ := (hb n).exists_pow_smul_eq_zero ha (m := QuotientAddGroup.mk ⟨x, hx⟩)
      ((mk_eq_zero_iff (M := N) ⟨_, map_mem_cycles u hx⟩).2 (mem_boundaries.1 h))
    rw [← map_pow] at hj
    exact ⟨j, mem_boundaries.2 ((mk_eq_zero_iff _).1 hj)⟩⟩
  have hN : N.IsInvertedAt (zeroCyclesMap φ a).1 := isInvertedAt_iff_bijective.2 fun n => by
    let := (zeroHomologyMap φ).toRingHom.toAlgebra
    obtain ⟨w, hw⟩ := IsLocalization.Away.algebraMap_isUnit (S := S.1.zeroHomology)
      (CommDGAlgCat.toZeroHomology R.1 a)
    exact (congrArg (fun r => Function.Bijective fun c : N.homology n => r • c) hw).mp
      (MulAction.bijective w)
  obtain ⟨L, K, h, e, hdeg, hδ, q, s, hinj, he, hrange, hqh, hqe, hdege, hs, hsq⟩ :=
    exists_fibreModel f
  have hq : IsCellQuotient (mapBasis h hdeg hδ) q h e :=
    ⟨hinj, he, hrange, hdeg, hdege, mapBasis_gen h hdeg hδ, hqh, hqe⟩
  refine ⟨L, K, T, h, e, hdeg, hδ, q, s, hq, hs, hq.isTorsionAt a.2.1 a.2.2 ?_,
    IsInvertedAt.of_quasiIsomorphisms a.2.1 a.2.2 ht.quasiIsomorphisms hN⟩
  refine IsIsoAwayFrom.of_precomp a.2.1 a.2.2 hs (hsq ▸ ?_)
  exact IsIsoAwayFrom.of_postcomp a.2.1 a.2.2 ht.quasiIsomorphisms (hf ▸ hu)

end DerivedGeometry
